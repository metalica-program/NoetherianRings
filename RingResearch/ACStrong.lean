module

public import RingResearch.ACAnswer
public import RingResearch.ACIdeal

@[expose] public section


/-!
# Problems 4(a), (b) and (c), with the full lattice of two-sided ideals
-/

namespace RingResearch
open RingResearch.Infinite

attribute [local instance] Infinite.coeffZero Infinite.opNontrivial

/-- All nonzero proper two-sided ideals are listed in a single
strictly descending sequence. Every proper two-sided ideal is
completely prime, and products of two-sided ideals are intersections. -/
theorem problem4ac :
    ∃ (R : Type) (_ : Ring R), IsDomain R ∧ IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ ∧
    ∃ P : ℕ → Ideal R,
      (∀ n, (P n).IsTwoSided ∧ (P n).IsPrime ∧ P n ≠ ⊥) ∧ StrictAnti P ∧
      (∀ x, (∀ n, x ∈ P n) → x = 0) ∧
      (∀ J : Ideal R, J.IsTwoSided → J ≠ ⊥ → J ≠ ⊤ → ∃! n, J = P n) ∧
      (∀ J : Ideal R, J.IsTwoSided → J ≠ ⊤ → J.IsPrime) ∧
      (∀ I J : Ideal R, I.IsTwoSided → J.IsTwoSided → I * J = I ⊓ J) ∧
      (∀ J : Ideal R, J.IsTwoSided → J ≠ ⊥ →
        ∃ Q : Ideal R, Q.IsTwoSided ∧ Q.IsPrime ∧ ⊥ < Q ∧ Q < J) := by
  let r := exampleTower
  have h : r.Local := r.local_of_check system.family.checked
  exact ⟨r.S 0,inferInstance,r.domain,r.noether_left h,r.noether_right h,r.prime,
    fun i => ⟨r.two i,r.completely_prime i,r.nonzero i⟩,
    strictAnti_nat_of_succ_lt r.descending,r.vanishes,
    fun J _ hj pj => r.classify J hj pj,fun J _ pj => r.all_prime J pj,
    fun I J _ _ => r.product I J,fun J _ hj => r.no_smallest J hj⟩

end RingResearch
