module

public import RingResearch.NHAnswer

@[expose] public section


/-!
# An eigenvariable outside every proper ideal

The localized coefficient ring has variables in disjoint blocks.
No proper ideal of the skew ring can contain all these variables.
-/

namespace RingResearch.Height.Nagata
open MvPolynomial

theorem u_pow_injective (i : Idx) : Function.Injective (fun n : ℕ => u i ^ n) := by
  intro m n h
  change embed (X i) ^ m = embed (X i) ^ n at h
  rw [← map_pow, ← map_pow, X_pow_eq_monomial, X_pow_eq_monomial] at h
  have e := monomial_left_injective one_ne_zero (emb_inj h)
  simpa using congrArg (fun f : Exp => f i) e

variable {T : Type} [Ring T]

theorem variable_exists (E : Poly (σ u u_ne) T) (J : Ideal T) (hne : J ≠ ⊤) :
    ∃ (y : H K) (v : K), E.C y ∉ J ∧ v ≠ 0 ∧ Function.Injective (fun n : ℕ => v ^ n) ∧
      σ u u_ne y = algebraMap K (H K) v * y := by
  have ex : ∃ i : Idx, E.C (inc (X i)) ∉ J := by
    by_contra! hall
    let a : Idx := ⟨1,0⟩
    let b : Idx := ⟨2,0⟩
    have cover (n : ℕ) : drop n n (X b : B K) = X b ∨ drop n n (X a : B K) = X a := by
      rw [drop_x,drop_x]
      by_cases h : n = 2
      · right
        exact ite_eq_right (by simp [a,h])
      · left
        exact ite_eq_right (fun hh => h hh.1.symm)
    obtain ⟨t, ht⟩ := fresh (X a) (X b) (X_ne_zero a) (X_ne_zero b) cover
    apply hne
    apply J.eq_top_of_isUnit_mem _ ((unit ⟨_,ht⟩).map E.C)
    change E.C (inc (X b + X a * t)) ∈ J
    rw [mul_comm (X a),map_add,map_mul,map_add,map_mul]
    exact J.add_mem (hall b) (J.mul_mem_left _ (hall a))
  obtain ⟨i, hi⟩ := ex
  refine ⟨inc (X i), u i, hi, u_ne i, u_pow_injective i, ?_⟩
  rw [act,base,← map_mul]
  exact congrArg inc (scale_x u i)

end RingResearch.Height.Nagata
