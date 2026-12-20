module

public import RingResearch.ADUpper
public import RingResearch.ADLower
public import RingResearch.ACStrong
public import RingResearch.ModuleVersion

@[expose] public section


/-!
# Exact Gabriel–Rentschler dimensions of the descending-chain example
-/

namespace RingResearch
open RingResearch.Infinite

attribute [local instance] Infinite.coeffZero Infinite.opNontrivial

/-- The smallest possible ordinal on either side of a counterexample
to the descending chain condition for completely prime ideals is attained. -/
theorem problem4_dimensions :
    ∃ (R : Type) (_ : Ring R), IsDomain R ∧ IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ ∧
      KrullEq R Ordinal.omega0 R ∧ KrullEq Rᵐᵒᵖ Ordinal.omega0 Rᵐᵒᵖ ∧
      ∃ P : ℕ → Ideal R,
        (∀ n, (P n).IsTwoSided ∧ (P n).IsPrime ∧ P n ≠ ⊥) ∧ StrictAnti P ∧
        (∀ x, (∀ n, x ∈ P n) → x = 0) ∧
        (∀ I : Ideal R, I.IsTwoSided → I ≠ ⊥ → I ≠ ⊤ → ∃! n, I = P n) := by
  let r := exampleTower
  have h : r.Local := r.local_of_check system.family.checked
  have st : StrictAnti r.prime := strictAnti_nat_of_succ_lt r.descending
  have l : ExactDev Ordinal.omega0 (Ideal (r.S 0)) :=
    ⟨system.family.upperL,Over.omega st r.completely_prime⟩
  have e : ExactDev Ordinal.omega0 (Ideal (r.S 0)ᵐᵒᵖ) :=
    ⟨system.family.upperR,lower_op r.two st r.completely_prime⟩
  exact ⟨r.S 0,inferInstance,r.domain,r.noether_left h,r.noether_right h,
    krullEq_iff.mpr l,krullEq_iff.mpr e,r.prime,
    fun i => ⟨r.two i,r.completely_prime i,r.nonzero i⟩,st,r.vanishes,
    fun I _ ni pi => r.classify I ni pi⟩

end RingResearch
