module

public import RingResearch.NHChain
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section


/-!
# Disjoint blocks of variables and the Nagata localization
-/

noncomputable section
namespace RingResearch.Height.Nagata
open MvPolynomial

abbrev Idx := Σ n : ℕ, Fin n
abbrev B (k : Type) [Field k] := MvPolynomial Idx k

variable {k : Type} [Field k]

def cutVar (n j : ℕ) (i : Idx) : B k :=
  if i.1 = n ∧ i.2.val < j then 0 else X i

def drop (n j : ℕ) : B k →ₐ[k] B k := aeval (cutVar n j)

theorem drop_x (n j : ℕ) (i : Idx) :
    drop n j (X i : B k) = if i.1 = n ∧ i.2.val < j then 0 else X i := by
  rw [drop,aeval_X]; rfl

theorem drop_c (n j : ℕ) (c : k) : drop n j (C c) = C c := by
  rw [drop,aeval_C]; rfl

theorem drop_zero (n : ℕ) (f : B k) : drop n 0 f = f := by
  have hh : drop n 0 = AlgHom.id k (B k) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [drop_x]
  rw [hh]; rfl

theorem absorb {i j : ℕ} (n : ℕ) (h : i ≤ j) (f : B k) :
    drop n j (drop n i f) = drop n j f := by
  have hh : (drop n j).comp (drop n i) = (drop n j : B k →ₐ[k] B k) := by
    apply MvPolynomial.algHom_ext
    intro a
    rw [AlgHom.comp_apply,drop_x n i]
    split
    · next ha => rw [map_zero,drop_x,ite_eq_left ⟨ha.1,lt_of_lt_of_le ha.2 h⟩]
    · rfl
  exact DFunLike.congr_fun hh f

theorem commute (n j m l : ℕ) (f : B k) :
    drop n j (drop m l f) = drop m l (drop n j f) := by
  have hh : (drop n j).comp (drop m l) = (drop m l).comp (drop n j : B k →ₐ[k] B k) := by
    apply MvPolynomial.algHom_ext
    intro a
    rw [AlgHom.comp_apply,AlgHom.comp_apply,drop_x n j a,drop_x m l a]
    by_cases h : a.1 = n ∧ a.2.val < j <;> by_cases h' : a.1 = m ∧ a.2.val < l
    · rw [ite_eq_left h,ite_eq_left h',map_zero,map_zero]
    · rw [ite_eq_left h,ite_eq_right h',map_zero,drop_x,ite_eq_left h]
    · rw [ite_eq_right h,ite_eq_left h',map_zero,drop_x,ite_eq_left h']
    · rw [ite_eq_right h,ite_eq_right h',drop_x,drop_x,ite_eq_right h,ite_eq_right h']
  exact DFunLike.congr_fun hh f

theorem drop_high (f : B k) : ∃ d, ∀ n ≥ d, drop n n f = f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0,fun n _ => drop_c n n a⟩
  | add f g hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    exact ⟨max a b,fun n hn => by rw [map_add,ha _ (by omega),hb _ (by omega)]⟩
  | mul_X f i hf =>
    obtain ⟨a,ha⟩ := hf
    refine ⟨max a (i.1+1),fun n hn => ?_⟩
    rw [map_mul,ha _ (by omega),drop_x,ite_eq_right (by omega)]

def S (k : Type) [Field k] : Submonoid (B k) where
  carrier := {f | ∀ n, drop n n f ≠ 0}
  one_mem' := fun n => by rw [map_one]; exact one_ne_zero
  mul_mem' := by
    intro a b ha hb n
    rw [map_mul]
    exact mul_ne_zero (ha n) (hb n)

abbrev H (k : Type) [Field k] := Localization (S k)

def inc : B k →+* H k := algebraMap (B k) (H k)

theorem good (k : Type) [Field k] : S k ≤ nonZeroDivisors (B k) := by
  intro f hf
  exact mem_nonZeroDivisors_of_ne_zero (fun h => hf 0 (by rw [drop_zero,h]))

instance : IsDomain (H k) := IsLocalization.isDomain_of_le_nonZeroDivisors (H k) (good k)

theorem injective : Function.Injective (inc (k := k)) := IsLocalization.injective (H k) (good k)

theorem unit (s : S k) : IsUnit (inc s.val) := IsLocalization.map_units (H k) s

theorem denom (x : H k) : ∃ f : B k, ∃ s : S k, x * inc s.val = inc f := by
  obtain ⟨⟨f,s⟩,hs⟩ := IsLocalization.surj (S k) x
  exact ⟨f,s,hs⟩

theorem fresh (f q : B k) (hf : f ≠ 0)
    (hq : q ≠ 0) (cover : ∀ n, drop n n q = q ∨ drop n n f = f) :
    ∃ t : B k, q + f * t ∈ S k := by
  obtain ⟨d,hd⟩ := drop_high q
  let r := d+1
  let a : Idx := ⟨r,⟨0,Nat.succ_pos _⟩⟩
  have hr : drop r r q = q := hd r (Nat.le_succ d)
  have hx : drop r r (X a : B k) = 0 := by
    rw [drop_x,ite_eq_left ⟨rfl,a.2.isLt⟩]
  refine ⟨X a,?_⟩
  intro n hn
  rw [map_add,map_mul] at hn
  have hz := congrArg (drop r r) hn
  rw [map_add,map_mul,commute r r n n (X a),hx,map_zero,mul_zero,add_zero,commute,hr,map_zero] at hz
  rcases cover n with h | h
  · exact hq (h.symm.trans hz)
  · have nr : r ≠ n := by
      rintro rfl
      exact hq (hr.symm.trans hz)
    rw [hz,zero_add,h,drop_x,ite_eq_right (fun h => nr h.1)] at hn
    exact mul_ne_zero hf (X_ne_zero a) hn

end RingResearch.Height.Nagata
