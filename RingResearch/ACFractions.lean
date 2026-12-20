module

public import RingResearch.ACOperators
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.LinearCombination

@[expose] public section


/-!
# Derivations of a fraction field, by implicit differentiation
-/

noncomputable section
namespace RingResearch.Infinite

variable {R F : Type} [CommRing R] [Nontrivial R] [Field F]
  [Algebra R F] [IsFractionRing R F]

structure OnRing (R F : Type) [CommRing R] [Field F] [Algebra R F] where
  d : R → F
  sum : ∀ a b, d (a+b) = d a+d b
  product : ∀ a b, d (a*b) = d a * algebraMap R F b + algebraMap R F a * d b

namespace OnRing
variable (D : OnRing R F)

local notation "ι" => algebraMap R F

def Pair (z w : F) := ∃ a b, ι b ≠ 0 ∧ ι a = z*ι b ∧ D.d a = w*ι b + z*D.d b

theorem exists_pair (z : F) : ∃ w, D.Pair z w := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective R z
  have e : ι b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  refine ⟨(D.d a - z*D.d b) / ι b,a,b,e,(div_eq_iff e).mp he,?_⟩
  rw [div_mul_cancel₀ _ e,sub_add_cancel]

omit [Nontrivial R] in
theorem unique {z w v : F} (hw : D.Pair z w) (hv : D.Pair z v) : w = v := by
  obtain ⟨a,b,hb,ua,da⟩ := hw
  obtain ⟨c,e,he,uc,dc⟩ := hv
  have id : a*e = c*b := by
    apply IsFractionRing.injective R F
    rw [map_mul,map_mul,ua,uc]; ring
  have hh := congrArg D.d id
  rw [D.product,D.product,da,dc,ua,uc] at hh
  apply mul_right_cancel₀ (mul_ne_zero hb he)
  linear_combination hh

variable {D}

omit [Nontrivial R] [IsFractionRing R F] in
theorem Pair.add {z w y v : F} (hw : D.Pair z w) (hv : D.Pair y v) :
    D.Pair (z+y) (w+v) := by
  obtain ⟨a,b,hb,ua,da⟩ := hw
  obtain ⟨c,e,he,uc,dc⟩ := hv
  refine ⟨a*e+c*b,b*e,by rw [map_mul]; exact mul_ne_zero hb he,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,ua,uc]; ring
  · rw [D.sum,D.product,D.product,D.product,map_mul,da,dc,ua,uc]; ring

omit [Nontrivial R] [IsFractionRing R F] in
theorem Pair.mul {z w y v : F} (hw : D.Pair z w) (hv : D.Pair y v) :
    D.Pair (z*y) (w*y+z*v) := by
  obtain ⟨a,b,hb,ua,da⟩ := hw
  obtain ⟨c,e,he,uc,dc⟩ := hv
  refine ⟨a*c,b*e,by rw [map_mul]; exact mul_ne_zero hb he,?_,?_⟩
  · rw [map_mul,map_mul,ua,uc]; ring
  · rw [D.product,D.product,map_mul,da,dc,ua,uc]; ring

variable (D)

omit [Nontrivial R] [IsFractionRing R F] in
theorem pair_scalar (a) : D.Pair (ι a) (D.d a) := by
  have h := D.product 1 1
  rw [one_mul,map_one,mul_one,one_mul] at h
  have e : D.d 1 = 0 := (add_left_cancel ((add_zero _).trans h)).symm
  exact ⟨a,1,by simp,by simp,by simp [e]⟩

def lift : F →+ F where
  toFun x := (D.exists_pair x).choose
  map_add' x y := D.unique (D.exists_pair _).choose_spec
    ((D.exists_pair x).choose_spec.add (D.exists_pair y).choose_spec)
  map_zero' := by
    have h := D.pair_scalar 0
    have e := D.sum 0 0
    rw [add_zero] at e
    rw [map_zero,show D.d 0 = 0 from (add_left_cancel ((add_zero _).trans e)).symm] at h
    exact D.unique (D.exists_pair _).choose_spec h

theorem leib : Leib D.lift := fun a b =>
  D.unique (D.exists_pair _).choose_spec
    ((D.exists_pair a).choose_spec.mul (D.exists_pair b).choose_spec)

theorem apply (a) : D.lift (ι a) = D.d a :=
  D.unique (D.exists_pair _).choose_spec (D.pair_scalar a)

end OnRing
end RingResearch.Infinite
