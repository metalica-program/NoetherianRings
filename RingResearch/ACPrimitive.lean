module

public import RingResearch.ACRetract
public import RingResearch.ACStrong

@[expose] public section


/-!
# A two-sided Noetherian fully prime domain which is primitive on neither side

The quantifiers range over actual simple modules of arbitrary universe
levels. Right modules are expressed as left modules over the opposite ring.
-/

universe u v

namespace RingResearch
open RingResearch.Infinite
attribute [local instance] Infinite.coeffZero Infinite.opNontrivial

theorem nonprimitive :
    ∃ (R : Type) (_ : Ring R), IsDomain R ∧ IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ ∧
    (∀ J : Ideal R, J.IsTwoSided → J ≠ ⊤ → J.IsPrime) ∧
    (∀ (M : Type u) [AddCommGroup M] [Module R M] [IsSimpleModule R M], ¬ FaithfulSMul R M) ∧
    (∀ (N : Type v) [AddCommGroup N] [Module Rᵐᵒᵖ N] [IsSimpleModule Rᵐᵒᵖ N],
      ¬ FaithfulSMul Rᵐᵒᵖ N) := by
  let r := exampleTower
  have h : r.Local := r.local_of_check system.family.checked
  have nl := r.noether_left h
  have nr := r.noether_right h
  exact ⟨r.S 0,inferInstance,r.domain,nl,nr,fun J _ pj => r.all_prime J pj,
    fun M _ _ _ => r.ret_pointwise.unfaithful r.ret_ne M,
    fun N _ _ _ => r.ret_pointwise.rev.unfaithful r.ret_op_ne N⟩

end RingResearch
