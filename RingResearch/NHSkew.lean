module

public import Mathlib.Algebra.SkewPolynomial.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Algebra.Ring.Aut

@[expose] public section


namespace RingResearch.Height
open MulOpposite

/-!
# Coordinates for skew polynomial rings with an automorphism

Left coefficients, X a = σ(a) X. The opposite uses the inverse automorphism.
-/

structure Poly {H : Type} [CommRing H] (σ : RingAut H) (T : Type) [Ring T] where
  term : ℕ → H → T
  coeff : ℕ → T →+ H
  ext : ∀ {x y}, (∀ i, coeff i x = coeff i y) → x = y
  finite : ∀ x, ∃ n : ℕ, ∀ i, n < i → coeff i x = 0
  same : ∀ i a, coeff i (term i a) = a
  other : ∀ {i j}, i ≠ j → ∀ a, coeff i (term j a) = 0
  one : term 0 1 = 1
  mul : ∀ i j a b, term i a * term j b = term (i+j) (a * (σ^i) b)

variable {H T : Type} [CommRing H] [Ring T] {σ : RingAut H}

@[instance_reducible] def natAction (σ : RingAut H) : MulSemiringAction (Multiplicative ℕ) H where
  smul n a := (σ ^ n.toAdd) a
  one_smul a := by change (σ^0) a = a; rw [pow_zero,RingAut.one_apply]
  mul_smul m n a := by
    change (σ ^ (m.toAdd+n.toAdd)) a = (σ ^ m.toAdd) ((σ ^ n.toAdd) a)
    rw [pow_add,RingAut.mul_apply]
  smul_zero n := map_zero (σ^n.toAdd)
  smul_add n a b := map_add (σ^n.toAdd) a b
  smul_one n := map_one (σ^n.toAdd)
  smul_mul n a b := map_mul (σ^n.toAdd) a b

open SkewPolynomial in
noncomputable def standard (σ : RingAut H) :
    let _ := natAction σ
    Poly σ (SkewPolynomial H) := by
  let _ := natAction σ
  exact {
    term := fun i x => monomial i x
    coeff := fun i => {
      toFun := fun x => coeff x i
      map_zero' := coeff_zero _
      map_add' := fun x y => coeff_add x y i
    }
    ext := fun h => SkewPolynomial.ext h
    finite := fun x => ⟨x.support.sup id,fun i hi => notMem_support_iff.mp
      fun he => hi.not_ge (Finset.le_sup (f := id) he)⟩
    same := fun i a => by change coeff (monomial i a) i = a; rw [coeff_monomial,ite_eq_left rfl]
    other := fun h a => by
      change coeff (monomial _ a) _ = 0
      rw [coeff_monomial,ite_eq_right h.symm]
    one := monomial_zero_one
    mul := fun i j a b => by rw [monomial_mul_monomial,φ_iterate_apply]; rfl
  }

namespace Poly

variable (E : Poly σ T)

theorem term_zero (n : ℕ) : E.term n 0 = 0 := by
  apply E.ext
  intro i
  by_cases hi : i = n
  · subst i; rw [E.same,map_zero]
  · rw [E.other hi,map_zero]

theorem term_add (n : ℕ) (x y : H) :
    E.term n (x+y) = E.term n x + E.term n y := by
  apply E.ext
  intro i
  rw [map_add]
  by_cases hi : i = n
  · subst i; rw [E.same,E.same,E.same]
  · rw [E.other hi,E.other hi,E.other hi,zero_add]

def C : H →+* T where
  toFun := E.term 0
  map_zero' := E.term_zero 0
  map_add' := E.term_add 0
  map_one' := E.one
  map_mul' a b := by rw [E.mul,pow_zero,RingAut.one_apply,zero_add]

def X : T := E.term 1 1

def w : T := E.X - 1

theorem C_inj : Function.Injective E.C := by
  intro a b h
  change E.term 0 a = E.term 0 b at h
  simpa only [E.same] using congrArg (E.coeff 0) h

theorem C_term (b : H) (i : ℕ) (a : H) :
    E.C b * E.term i a = E.term i (b*a) := by
  change E.term 0 b * _ = _
  rw [E.mul,zero_add,pow_zero,RingAut.one_apply]

theorem X_term (i : ℕ) (a : H) : E.X * E.term i a = E.term (i+1) (σ a) := by
  rw [X,E.mul, one_mul,pow_one,add_comm]

theorem XC (a : H) : E.X * E.C a = E.C (σ a) * E.X := by
  change E.X * E.term 0 a = E.C _ * E.term 1 1
  rw [E.X_term,E.C_term,mul_one]

theorem term_eq (n : ℕ) (a : H) : E.term n a = E.C a * E.X^n := by
  induction n with
  | zero => rw [pow_zero,mul_one]; rfl
  | succ n ih => rw [pow_succ,← mul_assoc,← ih,X,E.mul,map_one,mul_one]

def Fits (x : T) (n : ℕ) := ∀ i, n < i → E.coeff i x = 0

theorem expand {x : T} {n : ℕ} (hx : E.Fits x n) :
    ∑ i ∈ Finset.range (n+1), E.term i (E.coeff i x) = x := by
  apply E.ext
  intro i
  rw [map_sum]
  by_cases hi : i ≤ n
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      (fun j _ hh => E.other hh.symm _),E.same]
  · rw [hx i (lt_of_not_ge hi),Finset.sum_eq_zero]
    intro j hj
    exact E.other (show i ≠ j from fun e => hi (e ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hj))) _

theorem induction {P : T → Prop} (x : T) (hz : P 0)
    (ha : ∀ u v, P u → P v → P (u+v)) (ht : ∀ i b, P (E.term i b)) : P x := by
  obtain ⟨n,hn⟩ := E.finite x
  rw [← E.expand (n := n) hn]
  exact Finset.sum_induction _ _ ha hz fun _ _ => ht _ _

def opposite : Poly σ⁻¹ Tᵐᵒᵖ where
  term i a := op (E.term i ((σ^i) a))
  coeff i := (σ^i).symm.toAddEquiv.toAddMonoidHom.comp
    ((E.coeff i).comp opAddEquiv.symm.toAddMonoidHom)
  ext := fun {_ _} h => unop_injective (E.ext (fun i => (σ^i).symm.injective (h i)))
  finite x := by
    obtain ⟨n,h⟩ := E.finite x.unop
    refine ⟨n, fun i hi => ?_⟩
    change (σ^i).symm (E.coeff i x.unop) = 0
    rw [h i hi,map_zero]
  same i a := by
    change (σ^i).symm (E.coeff i (E.term i ((σ^i) a))) = a
    rw [E.same,RingEquiv.symm_apply_apply]
  other := by
    intro i j hij a
    change (σ^i).symm (E.coeff i (E.term j ((σ^j) a))) = 0
    rw [E.other hij,map_zero]
  one := by rw [map_one,E.one,op_one]
  mul i j a b := by
    rw [← op_mul, E.mul, add_comm i j, pow_add,RingAut.mul_apply, map_mul,
      inv_pow,RingAut.inv_apply,RingEquiv.apply_symm_apply,map_mul,mul_comm]

theorem op_C (a : H) : E.opposite.C a = op (E.C a) := by
  change op (E.term 0 ((σ^0) a)) = _
  rw [pow_zero,RingAut.one_apply]
  rfl

theorem op_w : E.opposite.w = op E.w := by
  change op (E.term 1 ((σ^1) 1)) - 1 = _
  rw [map_one]
  rfl

end Poly
end RingResearch.Height
