module

public import RingResearch.Answers
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section


/-!
# Direct comparison with the module-quotient definition

No dimension notion for the prime spectrum is used. Define the upper
bound again, this time recursively in terms of the actual successive
quotient modules. Prove equivalence and state both answers in that notation.
-/

namespace RingResearch
open Set Filter

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]

abbrev Section (U L : Submodule R M) := U ⧸ L.comap U.subtype

noncomputable def sectionIso {U L : Submodule R M} (h : L ≤ U) :
    Submodule R (Section U L) ≃o Icc L U := by
  let e := Submodule.MapSubtype.orderIso U
  let l : Submodule R U := L.comap U.subtype
  have he : (e l).val = L := by
    change Submodule.map U.subtype (L.comap U.subtype) = L
    rw [Submodule.map_comap_subtype,inf_eq_right.mpr h]
  let f (V : Ici l) : Icc L U :=
    ⟨(e V.val).val, he ▸ (show (e l).val ≤ (e V.val).val from e.monotone V.property),
      (e V.val).property⟩
  refine (Submodule.comapMkQRelIso l).trans (OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff f (fun _ _ => e.le_iff_le)) ?_)
  intro W
  obtain ⟨Z,hZ⟩ := e.surjective ⟨W.val,W.property.2⟩
  have hz : l ≤ Z := by
    apply e.le_iff_le.mp
    change (e l).val ≤ (e Z).val
    rw [he,hZ]
    exact W.property.1
  exact ⟨⟨Z,hz⟩,Subtype.ext (show (e Z).val = W.val from congrArg Subtype.val hZ)⟩

/-- At most a, directly on modules. The exceptional case below any
ordinal (including zero) is the zero module. -/
def KrullLE (R : Type) [Ring R] (a : Ord) (M : Type)
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ f : ℕ → Submodule R M, Antitone f →
    ∀ᶠ i in atTop, Subsingleton (Section (f i) (f (i+1))) ∨
      ∃ b : Iio a, KrullLE R b.val (Section (f i) (f (i+1)))
termination_by a
decreasing_by exact b.property

def KrullEq (R : Type) [Ring R] (a : Ord) (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  KrullLE R a M ∧ Nontrivial M ∧ ∀ b, b < a → ¬KrullLE R b M

theorem below_iso_iff {a : Ord} {X Y : Type} [PartialOrder X] [PartialOrder Y]
    (e : X ≃o Y) : Below a X ↔ Below a Y :=
  ⟨fun h => h.pull e.symm.toOrderEmbedding, fun h => h.pull e.toOrderEmbedding⟩

theorem krullLE_iff {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {a : Ord} :
    KrullLE R a M ↔ Dev a (Submodule R M) := by
  rw [KrullLE,dev_iff]
  apply forall_congr'
  intro f
  apply forall_congr'
  intro hf
  have hh (i : ℕ) :
      (Subsingleton (Section (f i) (f (i+1))) ∨
        ∃ b : Iio a, KrullLE R b.val (Section (f i) (f (i+1)))) ↔
      Below a (Icc (f (i+1)) (f i)) := by
    rw [← below_iso_iff (sectionIso (hf i.le_succ)),Below,Submodule.subsingleton_iff]
    apply or_congr_right
    constructor
    · rintro ⟨⟨b,hb⟩,h⟩
      exact ⟨b,hb,krullLE_iff.mp h⟩
    · rintro ⟨b,hb,h⟩
      exact ⟨⟨b,hb⟩,krullLE_iff.mpr h⟩
  exact ⟨fun h => h.mono (fun i hi => (hh i).mp hi),fun h => h.mono (fun i hi => (hh i).mpr hi)⟩
termination_by a
decreasing_by all_goals exact hb

theorem krullEq_iff {a : Ord} : KrullEq R a M ↔ ExactDev a (Submodule R M) := by
  rw [KrullEq,ExactDev, Below,Submodule.subsingleton_iff,krullLE_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hnt,hlt⟩ (hs | ⟨b,hb,hd⟩)
    · exact false_of_nontrivial_of_subsingleton M
    · exact hlt b hb (krullLE_iff.mpr hd)
  · intro h
    exact ⟨not_subsingleton_iff_nontrivial.mp (fun hs => h (.inl hs)),
      fun b hb hd => h (.inr ⟨b,hb,krullLE_iff.mp hd⟩)⟩

theorem module_problem5 :
    ∃ (A : Type) (_ : Ring A), IsDomain A ∧ IsNoetherianRing A ∧ IsNoetherianRing Aᵐᵒᵖ ∧
      KrullEq A 2 A ∧ KrullEq Aᵐᵒᵖ 3 Aᵐᵒᵖ ∧ ¬KrullLE Aᵐᵒᵖ 2 Aᵐᵒᵖ := by
  obtain ⟨A,_,hd,hl,hr,ha,hb,hc⟩ := problem5
  exact ⟨A,_,hd,hl,hr,krullEq_iff.mpr ha,krullEq_iff.mpr hb,fun h => hc (krullLE_iff.mp h)⟩

theorem module_transfer_fails :
    ∃ (A : Type) (_ : Ring A), IsDomain A ∧ IsNoetherianRing A ∧ IsNoetherianRing Aᵐᵒᵖ ∧
      KrullEq Aᵐᵒᵖ 2 Aᵐᵒᵖ ∧ KrullEq A (Ordinal.omega0+1) A ∧
      ∀ n : ℕ, ¬KrullLE A n A := by
  obtain ⟨A,_,hd,hl,hr,ha,hb,hc⟩ := transfer_fails
  exact ⟨A,_,hd,hl,hr,krullEq_iff.mpr ha,krullEq_iff.mpr hb,fun n h => hc n (krullLE_iff.mp h)⟩

end RingResearch
