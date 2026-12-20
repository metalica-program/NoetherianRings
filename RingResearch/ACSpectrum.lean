module

public import RingResearch.ACPrimitive
public import RingResearch.ACAdjacent

@[expose] public section


/-!
# The primitive ideals are precisely the nonzero proper two-sided ideals

Both hands are included. All annihilators below are defined using
Mathlib's simple modules and unital module actions.
-/

universe u v

namespace RingResearch
open RingResearch.Infinite MulOpposite

namespace Infinite.Tower
variable {A : Type} [Ring A] (r : Tower A)

theorem neighbor (n : ℕ) :
    ∃ K : Ideal (r.S 0), K.IsTwoSided ∧ Adjacent (r.prime n) K := by
  cases n with
  | zero =>
    refine ⟨⊤,inferInstance,lt_top_iff_ne_top.mpr (r.completely_prime _).1,?_,?_⟩
    · intro H _ h
      exact le_of_eq ((H.eq_top_iff_one.mpr
        (r.covers_prefix 0 h ⟨1,(r.S _).one_mem,mul_one _⟩)).symm)
    · rw [r.product,inf_idem]
  | succ i =>
    refine ⟨r.prime i,inferInstance,r.descending i,?_,?_⟩
    · exact fun _ _ h z hz => r.covers_prefix (i+1) h ((r.factor_prime i z).mp hz)
    · rw [r.product,inf_idem]

theorem primitive_left [IsNoetherianRing (r.S 0)] (n : ℕ) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module (r.S 0) M),
      IsSimpleModule (r.S 0) M ∧ Module.annihilator (r.S 0) M = r.prime n := by
  obtain ⟨_,_,h⟩ := r.neighbor n
  exact h.primitive

theorem primitive_right [IsNoetherianRing (r.S 0)ᵐᵒᵖ] (n : ℕ) :
    ∃ (N : Type) (_ : AddCommGroup N) (_ : Module (r.S 0)ᵐᵒᵖ N),
      IsSimpleModule (r.S 0)ᵐᵒᵖ N ∧
      ∀ x : r.S 0, op x ∈ Module.annihilator (r.S 0)ᵐᵒᵖ N ↔ x ∈ r.prime n := by
  obtain ⟨_,_,h⟩ := r.neighbor n
  obtain ⟨N,g,m,s,e⟩ := h.rev.primitive
  exact ⟨N,g,m,s,fun x => by rw [e]; rfl⟩

end Infinite.Tower

attribute [local instance] Infinite.coeffZero Infinite.opNontrivial

theorem primitiveSpectrum :
    ∃ (R : Type) (_ : Ring R), IsDomain R ∧ IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ ∧
    (∀ J : Ideal R, J.IsTwoSided → J ≠ ⊤ → J.IsPrime) ∧
    (∀ (M : Type u) [AddCommGroup M] [Module R M] [IsSimpleModule R M], ¬ FaithfulSMul R M) ∧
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
  exact ⟨r.S 0,inferInstance,r.domain,nl,nr,fun J _ pj => r.all_prime J pj,
    fun M _ _ _ => r.ret_pointwise.unfaithful r.ret_ne M,
    fun N _ _ _ => r.ret_pointwise.rev.unfaithful r.ret_op_ne N,r.prime,
    fun i => ⟨r.two i,r.completely_prime i,r.nonzero i⟩,
    strictAnti_nat_of_succ_lt r.descending,r.vanishes,
    fun J _ hj pj => r.classify J hj pj,r.primitive_left,r.primitive_right⟩

end RingResearch
