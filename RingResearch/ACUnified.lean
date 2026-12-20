module

public import RingResearch.ACSpectrum
public import RingResearch.ADAnswer

@[expose] public section


/-!
# One ring realizing the ideal, primitive and module-dimension conclusions

All conclusions below use the same ring R and the same sequence P.
A two-sided ideal is explicitly required to be two-sided, and IsPrime
is the elementwise (complete) primeness condition. The right module
structures are encoded as left actions of the opposite ring.
-/

universe u v

namespace RingResearch
open RingResearch.Infinite MulOpposite

attribute [local instance] Infinite.coeffZero Infinite.opNontrivial

theorem problem4_unified :
    ∃ (R : Type) (_ : Ring R), IsDomain R ∧ IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ ∧
      KrullEq R Ordinal.omega0 R ∧ KrullEq Rᵐᵒᵖ Ordinal.omega0 Rᵐᵒᵖ ∧
      (∀ J : Ideal R, J.IsTwoSided → J ≠ ⊤ → J.IsPrime) ∧
      (∀ I J : Ideal R, I.IsTwoSided → J.IsTwoSided → I * J = I ⊓ J) ∧
      (∀ J : Ideal R, J.IsTwoSided → J ≠ ⊥ →
        ∃ Q : Ideal R, Q.IsTwoSided ∧ Q.IsPrime ∧ ⊥ < Q ∧ Q < J) ∧
      (∀ (M : Type u) [AddCommGroup M] [Module R M] [IsSimpleModule R M],
        ¬ FaithfulSMul R M) ∧
      (∀ (N : Type v) [AddCommGroup N] [Module Rᵐᵒᵖ N] [IsSimpleModule Rᵐᵒᵖ N],
        ¬ FaithfulSMul Rᵐᵒᵖ N) ∧
      ∃ P : ℕ → Ideal R,
        (∀ n, (P n).IsTwoSided ∧ (P n).IsPrime ∧ P n ≠ ⊥) ∧ StrictAnti P ∧
        (∀ x, (∀ n, x ∈ P n) → x = 0) ∧
        (∀ J : Ideal R, J.IsTwoSided → J ≠ ⊥ → J ≠ ⊤ → ∃! n, J = P n) ∧
        (∀ n, ∃ (M : Type) (_ : AddCommGroup M) (_ : Module R M),
          IsSimpleModule R M ∧ Module.annihilator R M = P n) ∧
        (∀ n, ∃ (N : Type) (_ : AddCommGroup N) (_ : Module Rᵐᵒᵖ N),
          IsSimpleModule Rᵐᵒᵖ N ∧ ∀ x : R, op x ∈ Module.annihilator Rᵐᵒᵖ N ↔ x ∈ P n) := by
  let r := exampleTower
  have h : r.Local := r.local_of_check system.family.checked
  have nl := r.noether_left h
  have nr := r.noether_right h
  have st : StrictAnti r.prime := strictAnti_nat_of_succ_lt r.descending
  have dl : ExactDev Ordinal.omega0 (Ideal (r.S 0)) :=
    ⟨system.family.upperL, Over.omega st r.completely_prime⟩
  have dr : ExactDev Ordinal.omega0 (Ideal (r.S 0)ᵐᵒᵖ) :=
    ⟨system.family.upperR, lower_op r.two st r.completely_prime⟩
  exact ⟨r.S 0, inferInstance, r.domain, nl, nr, krullEq_iff.mpr dl, krullEq_iff.mpr dr,
    fun J _ pj => r.all_prime J pj, fun I J _ _ => r.product I J,
    fun J _ hj => r.no_smallest J hj,
    fun M _ _ _ => r.ret_pointwise.unfaithful r.ret_ne M,
    fun N _ _ _ => r.ret_pointwise.rev.unfaithful r.ret_op_ne N,
    r.prime, fun i => ⟨r.two i, r.completely_prime i, r.nonzero i⟩, st, r.vanishes,
    fun J _ hj pj => r.classify J hj pj, r.primitive_left, r.primitive_right⟩

end RingResearch
