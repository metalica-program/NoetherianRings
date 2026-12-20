module

public import RingResearch.ADRestrict

@[expose] public section


/-!
# Cyclic quotients after one descent from T to a subring
-/

namespace RingResearch.Infinite
open Set

variable {A : Type} [Ring A] {T S R B D : Subring A} {X p : A}

theorem FinW.transfer {U V G H : AddSubgroup A}
    (h : FinW T U V) (le : U ≤ G) (le' : H ≤ V) : FinW T G H := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,hn.transfer le le'⟩

namespace Restrict
variable (r : Restrict T S B X) (d : Small B)
include r d

theorem small_pull (hp : p ∈ S) (nt : Cyclic T p) (xt : Cyclic T X)
    (dp : SmallC T p) (dx : SmallC T X) : SmallC S p := by
  obtain ⟨b,hb⟩ := d
  apply FinW.split ((closed_princ T p).smaller r.st)
  · let Y := Win S (principal p S ⊓ principal p T) (S.toAddSubgroup ⊓ principal p T)
    let f (W : Y) : Win S (principal X T) T.toAddSubgroup :=
      ⟨T.toAddSubgroup ⊓ W.val.comap (AddMonoidHom.mulLeft p),
        fun z hz => ⟨principal_le r.xt hz,W.property.1
          ⟨in_principal.mpr ⟨z,r.inside hz,rfl⟩,
            in_principal.mpr ⟨z,principal_le r.xt hz,rfl⟩⟩⟩,
        inf_le_left,((closed_self T).smaller r.st).meet (W.property.2.2.pre p)⟩
    obtain ⟨n,hn⟩ := r.small_restrict hb xt dx
    refine ⟨n,Dev.pull hn (OrderEmbedding.ofMapLEIff f ?_)⟩
    intro U V
    constructor
    · intro h z hz
      obtain ⟨x,hx,rfl⟩ := in_principal.mp (U.property.2.1 hz).2
      exact (h (show x ∈ (f U).val from ⟨hx,hz⟩)).2
    · intro h
      exact inf_le_inf le_rfl (AddSubgroup.comap_mono (show U.val ≤ V.val from h))
  · exact (r.small_restrict hb nt dp).transfer le_sup_right
      (sup_le (Subring.toAddSubgroup_mono r.st) (principal_le (r.st hp)))

theorem small_mirror (dd : Small D) (dr : D ≤ R) (dt : D ≤ T)
    (tx : ∀ t ∈ T, t * X ∈ R)
    (eqn : ∀ x ∈ R, ∃ a ∈ D, ∃ t ∈ T, a + t*X = x)
    (inv : ∀ a ∈ D, ∃ b ∈ T, X*a = b*X)
    (swap : ∀ y ∈ S, ∃ a ∈ R, y*X = X*a)
    (nt : Cyclic T p) (dp : SmallC T p) : SmallC R p := by
  obtain ⟨b,hb⟩ := d
  let L := T.toAddSubgroup.map (AddMonoidHom.mulRight X)
  have cl : ClosedR D L := by
    intro x hx a ha
    obtain ⟨y,hy,rfl⟩ := AddSubgroup.mem_map.mp hx
    obtain ⟨z,hz,he⟩ := inv a ha
    exact AddSubgroup.mem_map.mpr ⟨y*z,T.mul_mem hy hz,by
      change y*z*X = y*X*a
      rw [mul_assoc,← he,mul_assoc]⟩
  let Y := Win R (principal p R) R.toAddSubgroup
  let f (W : Y) : Win S (principal p T) T.toAddSubgroup := by
    refine ⟨T.toAddSubgroup ⊓ W.val.comap (AddMonoidHom.mulRight X),?_,inf_le_left,?_⟩
    · have pr : p ∈ R := W.property.2.1 (W.property.1 (principal_self _))
      intro z hz
      obtain ⟨y,hy,rfl⟩ := in_principal.mp hz
      have st : R ≤ T := by
        intro w hw
        obtain ⟨a,ha,t,ht,rfl⟩ := eqn w hw
        exact T.add_mem (dt ha) (T.mul_mem ht r.xt)
      refine ⟨T.mul_mem (st pr) hy,W.property.1 ?_⟩
      exact in_principal.mpr ⟨_,tx y hy,(mul_assoc _ _ _).symm⟩
    · intro x hx y hy
      obtain ⟨a,ha,e⟩ := swap y hy
      refine ⟨T.mul_mem hx.1 (r.st hy),?_⟩
      change x*y*X ∈ W.val
      rw [mul_assoc,e,← mul_assoc]
      exact W.property.2.2 hx.2 ha
  let g (W : Y) : Rights D :=
    ⟨D.toAddSubgroup ⊓ (W.val ⊔ L),bot_le,inf_le_left,
      (closed_self D).meet ((W.property.2.2.smaller dr).join cl)⟩
  obtain ⟨m,hm⟩ := r.small_restrict hb nt dp
  obtain ⟨n,hn⟩ := dd
  refine ⟨max m n, (Dev.prod (hm.mono (le_max_left m n)) (hn.mono (le_max_right m n))).pullStrict
    (g := fun W => (f W,g W)) ?_⟩
  intro U V l
  have le : U.val ≤ V.val := l.le
  apply lt_of_le_not_ge
  · exact ⟨inf_le_inf le_rfl (AddSubgroup.comap_mono le),
      inf_le_inf le_rfl (sup_le_sup le le_rfl)⟩
  intro e
  apply Dim.strict_split L (show U.val < V.val from l)
  · rintro z ⟨hz,hz'⟩
    obtain ⟨x,hx,rfl⟩ := AddSubgroup.mem_map.mp hz'
    exact ⟨(e.1 (show x ∈ (f V).val from ⟨hx,hz⟩)).2,AddSubgroup.mem_map.mpr ⟨x,hx,rfl⟩⟩
  · refine sup_le ?_ le_sup_right
    intro z hz
    obtain ⟨a,ha,t,ht,rfl⟩ := eqn z (V.property.2.1 hz)
    have h : t*X ∈ L := AddSubgroup.mem_map.mpr ⟨t,ht,rfl⟩
    have va : a ∈ (g V).val := by
      refine ⟨ha,?_⟩
      simpa using (V.val ⊔ L).sub_mem (AddSubgroup.mem_sup_left hz) (AddSubgroup.mem_sup_right h)
    exact (U.val ⊔ L).add_mem (e.2 va).2 (AddSubgroup.mem_sup_right h)

end Restrict
end RingResearch.Infinite
