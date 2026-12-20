module

public import RingResearch.ACMove

@[expose] public section


/-!
# Restriction on the side where the distinguished ideal is a left ideal
-/

namespace RingResearch.Infinite
open Height

variable {A : Type} [Ring A] {T S B R D : Subring A} {X : A}

theorem Restrict.mirror (r : Restrict T S B X) (dg : Regular D) (dr : D ≤ R)
    (dt : D ≤ T) (tx : ∀ t ∈ T, t * X ∈ R)
    (eqn : ∀ x ∈ R, ∃ d ∈ D, ∃ t ∈ T, d + t*X = x)
    (inv : ∀ d ∈ D, ∃ b ∈ T, X*d = b*X)
    (swap : ∀ y ∈ S, ∃ a ∈ R, y*X = X*a)
    {p : A} (nt : Cyclic T p) : Cyclic R p := by
  intro f hf w
  let L := T.toAddSubgroup.map (AddMonoidHom.mulRight X)
  apply stop_sum hf L
  · let g (n : ℕ) := T.toAddSubgroup ⊓ (f n).comap (AddMonoidHom.mulRight X)
    have gm : Monotone g := fun _ _ h => inf_le_inf le_rfl (AddSubgroup.comap_mono (hf h))
    have gw (n) : InWindow S (principal p T) T.toAddSubgroup (g n) := by
      have pr : p ∈ R := (w 0).2.1 ((w 0).1 (principal_self _))
      have pt : p ∈ T := by
        obtain ⟨d,hd,t,ht,rfl⟩ := eqn p pr
        exact T.add_mem (dt hd) (T.mul_mem ht r.xt)
      refine ⟨?_,inf_le_left,?_⟩
      · intro z hz
        obtain ⟨t,ht,rfl⟩ := in_principal.mp hz
        refine ⟨T.mul_mem pt ht,?_⟩
        change p*t*X ∈ f n
        rw [mul_assoc]
        exact (w n).1 (in_principal.mpr ⟨_,tx t ht,rfl⟩)
      · rintro x ⟨hx,hx'⟩ y hy
        obtain ⟨a,ha,he⟩ := swap y hy
        refine ⟨T.mul_mem hx (r.st hy),?_⟩
        change x*y*X ∈ f n
        rw [mul_assoc,he,← mul_assoc]
        exact (w n).2.2 hx' ha
    obtain ⟨d,hd⟩ := r.restrict nt _ gm gw
    refine ⟨d,fun m hm => le_antisymm (inf_le_inf (hf hm) le_rfl) ?_⟩
    rintro z ⟨hz,hz'⟩
    obtain ⟨t,ht,rfl⟩ := AddSubgroup.mem_map.mp hz'
    have hh : t ∈ g m := ⟨ht,hz⟩
    rw [← hd m hm] at hh
    exact ⟨hh.2,AddSubgroup.mem_map.mpr ⟨t,ht,rfl⟩⟩
  · have cl : ClosedR D L := by
      intro x hx y hy
      obtain ⟨t,ht,rfl⟩ := AddSubgroup.mem_map.mp hx
      obtain ⟨b,hb,he⟩ := inv y hy
      refine AddSubgroup.mem_map.mpr ⟨t*b,T.mul_mem ht hb,?_⟩
      change t*b*X = t*X*y
      rw [mul_assoc,← he,mul_assoc]
    let g (n : ℕ) := D.toAddSubgroup ⊓ (f n ⊔ L)
    have gm : Monotone g := fun _ _ h => inf_le_inf le_rfl (sup_le_sup (hf h) le_rfl)
    have gw (n) : InWindow D ⊥ D.toAddSubgroup (g n) :=
      ⟨bot_le,inf_le_left,(closed_self D).meet (((w n).2.2.smaller dr).join cl)⟩
    obtain ⟨d,hd⟩ := dg _ gm gw
    refine ⟨d,fun m hm => le_antisymm (sup_le_sup (hf hm) le_rfl) (sup_le ?_ le_sup_right)⟩
    intro z hz
    obtain ⟨a,ha,t,ht,rfl⟩ := eqn z ((w m).2.1 hz)
    have tX : t*X ∈ L := AddSubgroup.mem_map.mpr ⟨t,ht,rfl⟩
    have ag : a ∈ g m := ⟨ha,by
      have hx : a + t*X ∈ f m ⊔ L := AddSubgroup.mem_sup_left hz
      simpa using (f m ⊔ L).sub_mem hx (AddSubgroup.mem_sup_right tX)⟩
    rw [← hd m hm] at ag
    exact (f d ⊔ L).add_mem ag.2 (AddSubgroup.mem_sup_right tX)

end RingResearch.Infinite
