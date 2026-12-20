module

public import RingResearch.ACBase

@[expose] public section


/-!
# Restriction to a subring containing a principal right ideal

The subring need not be an idealizer. It suffices that constants modulo
every right ideal containing X are represented by a Noetherian subring.
-/

namespace RingResearch.Infinite
open Height

variable {A : Type} [Ring A]

structure Restrict (T S B : Subring A) (X : A) : Prop where
  bs : B ≤ S
  st : S ≤ T
  xt : X ∈ T
  inside : principal X T ≤ S.toAddSubgroup
  reg : Regular B
  kernel : ∀ U : AddSubgroup A, ClosedR T U → X ∈ U →
    ∀ z ∈ T, z * X ∈ U → ∃ b ∈ B, z - b ∈ U

namespace Restrict
variable {T S B : Subring A} {X : A} (r : Restrict T S B X)
include r

theorem horizontal {v : A} {U : AddSubgroup A} (hu : ClosedR T U) (hv : v * X ∈ U)
    {z : A} (lz : z ∈ U ⊔ principal v T) (hz : z * X ∈ U) :
    ∃ b ∈ B, z - v * b ∈ U := by
  obtain ⟨a,ha,t,ht,rfl⟩ := AddSubgroup.mem_sup.mp lz
  obtain ⟨x,hx,rfl⟩ := in_principal.mp ht
  have h₁ : v * (x * X) ∈ U := by
    rw [← mul_assoc]
    simpa only [add_mul,add_sub_cancel_left] using U.sub_mem hz (hu ha r.xt)
  obtain ⟨b,hb,he⟩ := r.kernel _ (hu.pre v) hv x hx h₁
  refine ⟨b,hb,?_⟩
  rw [add_sub_assoc,← mul_sub]
  exact U.add_mem ha he

theorem line_stop {v : A} {U : AddSubgroup A} (hu : ClosedR T U) (hv : v * X ∈ U)
    {f : ℕ → AddSubgroup A} (hf : Monotone f) (uf : ∀ i, U ≤ f i)
    (sf : ∀ i, ClosedR S (f i)) (wf : ∀ i, ∀ z ∈ f i, z * X ∈ U) :
    Stops (fun i => f i ⊓ (U ⊔ principal v T)) := by
  let g (i : ℕ) := B.toAddSubgroup ⊓ (f i).comap (AddMonoidHom.mulLeft v)
  have mg : Monotone g := fun _ _ h => inf_le_inf le_rfl (AddSubgroup.comap_mono (hf h))
  have wg (i) : InWindow B ⊥ B.toAddSubgroup (g i) :=
    ⟨bot_le,inf_le_left,(closed_self B).meet (((sf i).smaller r.bs).pre v)⟩
  obtain ⟨n,hn⟩ := r.reg _ mg wg
  refine ⟨n,fun m hm => le_antisymm (inf_le_inf (hf hm) le_rfl) ?_⟩
  rintro z ⟨hz,lz⟩
  obtain ⟨b,hb,hz'⟩ := r.horizontal hu hv lz (wf m z hz)
  have bg : b ∈ g m := ⟨hb,by
    change v*b ∈ f m
    simpa using (f m).sub_mem hz (uf m hz')⟩
  rw [← hn m hm] at bg
  have nb : v*b ∈ f n := bg.2
  exact ⟨by simpa using (f n).add_mem (uf n hz') nb,lz⟩

theorem kernel_stop {p : A} (nt : Cyclic T p) (U : AddSubgroup A)
    (w : InWindow T (principal p T) T.toAddSubgroup U)
    {f : ℕ → AddSubgroup A} (hf : Monotone f) (uf : ∀ i, U ≤ f i)
    (sf : ∀ i, ClosedR S (f i)) (tf : ∀ i, f i ≤ T.toAddSubgroup)
    (wf : ∀ i, ∀ z ∈ f i, z * X ∈ U) : Stops f := by
  let Y := {W : AddSubgroup A // InWindow T (principal p T) T.toAddSubgroup W}
  have ht : Noeth T (principal p T) T.toAddSubgroup := nt
  have := ht.wf
  have hw : WellFounded (fun V W : Y => W < V) := wellFounded_gt
  let P (V : Y) := ∀ g : ℕ → AddSubgroup A, Monotone g → (∀ i, V.val ≤ g i) →
    (∀ i, ClosedR S (g i)) → (∀ i, g i ≤ T.toAddSubgroup) →
    (∀ i, ∀ z ∈ g i, z * X ∈ V.val) → Stops g
  suffices all : ∀ V, P V from all ⟨U,w⟩ f hf uf sf tf wf
  intro V
  induction V using hw.induction with
  | h V ih =>
    intro g mg vg sg tg wg
    by_cases ex : ∃ v ∈ T, v * X ∈ V.val ∧ v ∉ V.val
    · obtain ⟨v,vt,hv,nv⟩ := ex
      let L : Y := ⟨V.val ⊔ principal v T,V.property.1.trans le_sup_left,
        sup_le V.property.2.1 (principal_le vt),V.property.2.2.join (closed_princ _ _)⟩
      have vl : V < L := show V.val < L.val from lt_of_le_not_ge le_sup_left
        (fun h => nv (h (AddSubgroup.mem_sup_right (principal_self T))))
      apply stop_sum mg L.val (r.line_stop V.property.2.2 hv mg vg sg wg)
      refine ih L vl _ (fun _ _ h => sup_le_sup (mg h) le_rfl) (fun _ => le_sup_right)
        (fun i => (sg i).join (L.property.2.2.smaller r.st))
        (fun i => sup_le (tg i) L.property.2.1) ?_
      intro i z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hz
      rw [add_mul]
      exact L.val.add_mem (vl.le (wg i x hx)) (L.property.2.2 hy r.xt)
    · refine ⟨0,fun n _ => le_antisymm (mg (Nat.zero_le _)) ?_⟩
      intro z hz
      apply vg 0
      by_contra h
      exact ex ⟨z,tg n hz,wg n z hz,h⟩

end Restrict

def core (T : Subring A) (V : AddSubgroup A) : AddSubgroup A where
  carrier := {z | ∀ t ∈ T, z * t ∈ V}
  zero_mem' := by intro t _; simp
  add_mem' := by
    intro x y hx hy t ht
    rw [add_mul]
    exact V.add_mem (hx t ht) (hy t ht)
  neg_mem' := by
    intro x hx t ht
    rw [neg_mul]
    exact V.neg_mem (hx t ht)

theorem core_mono (T : Subring A) : Monotone (core T) :=
  fun _ _ h _ hx t ht => h (hx t ht)

theorem core_le (T : Subring A) (V : AddSubgroup A) : core T V ≤ V := by
  intro z hz
  simpa using hz 1 T.one_mem

theorem closed_core (T : Subring A) (V : AddSubgroup A) : ClosedR T (core T V) := by
  intro x hx y hy z hz
  rw [mul_assoc]
  exact hx _ (T.mul_mem hy hz)

theorem le_core {T : Subring A} {U V : AddSubgroup A}
    (h : ClosedR T U) (he : U ≤ V) : U ≤ core T V :=
  fun _ hx _ ht => he (h hx ht)

namespace Restrict
variable {T S B : Subring A} {X : A} (r : Restrict T S B X)
include r

theorem restrict {p : A} (nt : Cyclic T p) :
    Noeth S (principal p T) T.toAddSubgroup := by
  intro f hf w
  have mc := (core_mono T).comp hf
  have wc (n) : InWindow T (principal p T) T.toAddSubgroup (core T (f n)) :=
    ⟨le_core (closed_princ _ _) (w n).1,(core_le T _).trans (w n).2.1,closed_core _ _⟩
  obtain ⟨d,hd⟩ := nt _ mc wc
  apply stop_tail (d := d)
  refine r.kernel_stop nt _ (wc d) (fun _ _ h => hf (Nat.add_le_add_left h d))
    (fun n => (core_le T _).trans (hf (Nat.le_add_right d n))) (fun _ => (w _).2.2)
    (fun _ => (w _).2.1) ?_
  intro i z hz
  have he : core T (f d) = core T (f (d+i)) := hd _ (Nat.le_add_right d i)
  rw [he]
  intro y hy
  rw [mul_assoc]
  exact (w _).2.2 hz (r.inside (in_principal.mpr ⟨_,hy,rfl⟩))

theorem pull {p : A} (nt : Cyclic T p) (xt : Cyclic T X) : Cyclic S p := by
  intro f hf w
  apply stop_sum hf (principal p T)
  · let g (n : ℕ) := T.toAddSubgroup ⊓ (f n).comap (AddMonoidHom.mulLeft p)
    have gm : Monotone g := fun _ _ h => inf_le_inf le_rfl (AddSubgroup.comap_mono (hf h))
    have gw (n) : InWindow S (principal X T) T.toAddSubgroup (g n) := by
      refine ⟨?_,inf_le_left,((closed_self T).smaller r.st).meet ((w _).2.2.pre p)⟩
      exact fun z hz => ⟨principal_le r.xt hz,(w n).1
        (in_principal.mpr ⟨z,r.inside hz,rfl⟩)⟩
    obtain ⟨d,hd⟩ := r.restrict xt _ gm gw
    refine ⟨d,fun m hm => le_antisymm (inf_le_inf (hf hm) le_rfl) ?_⟩
    rintro z ⟨hz,hz'⟩
    obtain ⟨x,hx,rfl⟩ := in_principal.mp hz'
    have hh : x ∈ g m := ⟨hx,hz⟩
    rw [← hd m hm] at hh
    exact ⟨hh.2,in_principal.mpr ⟨x,hx,rfl⟩⟩
  · by_cases hp : p ∈ T
    · exact r.restrict nt _ (fun _ _ h => sup_le_sup (hf h) le_rfl) fun n =>
        ⟨le_sup_right,sup_le ((w n).2.1.trans (Subring.toAddSubgroup_mono r.st))
          (principal_le hp),(w n).2.2.join ((closed_princ T p).smaller r.st)⟩
    · exact (hp (r.st ((w 0).2.1 ((w 0).1 (principal_self _))))).elim

end Restrict
end RingResearch.Infinite
