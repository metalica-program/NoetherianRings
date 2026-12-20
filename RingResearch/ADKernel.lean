module

public import RingResearch.ADWindow

@[expose] public section


/-!
# Uniform bounds on kernels of multiplication by a fixed operator

In any quotient of a Noetherian cyclic T-module, the elements killed
by X give an interval of S-submodules of dimension at most dim B.
The upper endpoint itself need not be a submodule.
-/

namespace RingResearch.Infinite.Restrict
open Set

variable {A : Type} [Ring A] {T S B : Subring A} {X : A} {b : ℕ}
    (r : Restrict T S B X) (d : Dim B ⊥ B.toAddSubgroup b)
include r d

theorem line_dim {v : A} {U V : AddSubgroup A}
    (hu : ClosedR T U) (hv : v*X ∈ U) (kv : ∀ z ∈ V, z * X ∈ U)
    (le : V ≤ U ⊔ principal v T) : Dim S U V b := by
  let f (W : Win S U V) : Rights B :=
    ⟨B.toAddSubgroup ⊓ W.val.comap (AddMonoidHom.mulLeft v),bot_le,inf_le_left,
      (closed_self B).meet ((W.property.2.2.smaller r.bs).pre v)⟩
  refine Dev.pull d (OrderEmbedding.ofMapLEIff f ?_)
  intro W Z
  constructor
  · intro h z hz
    have vz := W.property.2.1 hz
    obtain ⟨a,ha,he⟩ := r.horizontal hu hv (le vz) (kv _ vz)
    have hw : a ∈ (f W).val := by
      refine ⟨ha,?_⟩
      change v*a ∈ W.val
      simpa using W.val.sub_mem hz (W.property.1 he)
    have za : v * a ∈ Z.val := (h hw).2
    simpa using Z.val.add_mem (Z.property.1 he) za
  · intro h
    exact inf_le_inf le_rfl (AddSubgroup.comap_mono (show W.val ≤ Z.val from h))

theorem kernel_dim {p : A} (nt : Cyclic T p) {U V : AddSubgroup A}
    (w : InWindow T (principal p T) T.toAddSubgroup U)
    (vt : V ≤ T.toAddSubgroup) (kv : ∀ z ∈ V, z * X ∈ U) : Dim S U V b := by
  let Y := Win T (principal p T) T.toAddSubgroup
  have ht : Noeth T (principal p T) T.toAddSubgroup := nt
  have := ht.wf
  have hw : WellFounded (fun L M : Y => M < L) := wellFounded_gt
  let P (M : Y) := ∀ W : AddSubgroup A, W ≤ T.toAddSubgroup →
    (∀ z ∈ W, z * X ∈ M.val) → Dim S M.val W b
  suffices all : ∀ M, P M from all ⟨U,w⟩ V vt kv
  intro M
  induction M using hw.induction with
  | h M ih =>
    intro W wt kw
    by_cases sub : W ≤ M.val
    · exact (Dim.same S M.val b).transfer le_rfl sub
    obtain ⟨v,vw,nv⟩ := Set.not_subset.mp sub
    let L : Y := ⟨M.val ⊔ principal v T,M.property.1.trans le_sup_left,
      sup_le M.property.2.1 (principal_le (wt vw)),M.property.2.2.join (closed_princ _ _)⟩
    have ml : M.val ≤ L.val := le_sup_left
    have lt : M < L := lt_of_le_not_ge ml (fun h => nv
      (h (show v ∈ L.val from AddSubgroup.mem_sup_right (principal_self T))))
    refine Dim.split (L.property.2.2.smaller r.st) ?_ ?_
    · rw [inf_eq_left.mpr ml]
      exact r.line_dim d M.property.2.2 (kw v vw) (fun z hz => kw z hz.1) inf_le_right
    · rw [sup_eq_right.mpr ml]
      refine ih L lt _ (sup_le wt L.property.2.1) ?_
      intro z hz
      obtain ⟨u,hu,t,ht,rfl⟩ := AddSubgroup.mem_sup.mp hz
      rw [add_mul]
      exact L.val.add_mem (ml (kw _ hu)) (L.property.2.2 ht r.xt)

end RingResearch.Infinite.Restrict
