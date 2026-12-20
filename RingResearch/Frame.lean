module

public import RingResearch.Cyclic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.Ring.Opposite

@[expose] public section


/-!
# Coordinates on a twisted direct sum and on its opposite ring
-/

namespace RingResearch

open Set MulOpposite

class Binary (G : Type) [AddCommGroup G] : Prop where
  twice : ∀ g : G, g + g = 0
  closure : ∀ s : Finset G, ∃ U : Finset G, s ⊆ U ∧ 0 ∈ U ∧ ∀ g ∈ U, ∀ h ∈ U, g+h ∈ U

attribute [simp] Binary.twice

variable {G H A : Type} [AddCommGroup G] [CommRing H] [Ring A]

structure Action (G H : Type) [AddCommGroup G] [CommRing H] where
  act : G → H ≃+* H
  act_zero : ∀ x, act 0 x = x
  act_add : ∀ g h x, act (g+h) x = act g (act h x)

namespace Action
variable (α : Action G H)
@[simp] theorem twice [Binary G] (g : G) (x : H) : α.act g (α.act g x) = x := by
  rw [← α.act_add, Binary.twice, α.act_zero]

theorem dvd_iff (g : G) (x y : H) : α.act g x ∣ α.act g y ↔ x ∣ y := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨(α.act g).symm w,(α.act g).injective (by rw [map_mul, RingEquiv.apply_symm_apply, hw])⟩
  · exact fun h => map_dvd _ h

end Action

/-- Divisors in a single free orbit, generating all nonzero elements up to units. -/
structure Roots (α : Action G H) where
  c : G → H
  prime : ∀ g, Prime (c g)
  shift : ∀ g h, α.act g (c h) = c (g+h)
  distinct : ∀ {g h}, g ≠ h → ¬ c g ∣ c h
  residue : ∀ b x, ¬ c b ∣ x → ∃ y, c b ∣ 1-y*x
  factor : ∀ x : H, x ≠ 0 → ∃ u : H, IsUnit u ∧ ∃ l : List G, x = u * (l.map c).prod

/-- A coordinate is written on the left in `term g x`. -/
structure Frame (α : Action G H) (A : Type) [Ring A] where
  C : G → G → H
  C_zero : ∀ g, C 0 g = 1
  zero_C : ∀ g, C g 0 = 1
  coeff : G → A →+ H
  term : G → H → A
  ext : ∀ {x y}, (∀ g, coeff g x = coeff g y) → x = y
  finite : ∀ x, ∃ s : Finset G, ∀ g, g ∉ s → coeff g x = 0
  same : ∀ g x, coeff g (term g x) = x
  other : ∀ {g h}, g ≠ h → ∀ x, coeff g (term h x) = 0
  one : term 0 1 = 1
  mul : ∀ g h x y, term g x * term h y = term (g+h) (x * α.act g y * C g h)

namespace Frame

variable {α : Action G H} (E : Frame α A)

@[simp] theorem term_zero (g : G) : E.term g 0 = 0 := by
  apply E.ext
  intro h
  by_cases hh : h = g
  · subst h; rw [E.same, map_zero]
  · rw [E.other hh, map_zero]

theorem term_add (g : G) (x y : H) : E.term g (x+y) = E.term g x + E.term g y := by
  apply E.ext
  intro h
  rw [map_add]
  by_cases hh : h = g
  · subst h; rw [E.same, E.same, E.same]
  · rw [E.other hh, E.other hh, E.other hh, zero_add]

theorem term_inj (g : G) : Function.Injective (E.term g) := by
  intro x y h
  simpa only [E.same] using congrArg (E.coeff g) h

def scalar : H →+* A where
  toFun := E.term 0
  map_one' := E.one
  map_zero' := E.term_zero _
  map_add' := E.term_add _
  map_mul' x y := by rw [E.mul, zero_add, α.act_zero, E.C_zero, mul_one]

theorem scalar_inj : Function.Injective E.scalar := E.term_inj _

theorem scalar_term (x : H) (g : G) (y : H) :
    E.scalar x * E.term g y = E.term g (x*y) := by
  change E.term 0 x * _ = _
  rw [E.mul, zero_add, α.act_zero, E.C_zero, mul_one]

theorem term_scalar (g : G) (x y : H) :
    E.term g x * E.scalar y = E.term g (x * α.act g y) := by
  change _ * E.term 0 y = _
  rw [E.mul, add_zero, E.zero_C, mul_one]

theorem expand (x : A) (s : Finset G) (hs : ∀ g, g ∉ s → E.coeff g x = 0) :
    (∑ g ∈ s, E.term g (E.coeff g x)) = x := by
  classical
  apply E.ext
  intro h
  rw [map_sum]
  by_cases hh : h ∈ s
  · rw [Finset.sum_eq_single_of_mem h hh (fun g _ hg => E.other (Ne.symm hg) _), E.same]
  · rw [hs h hh, Finset.sum_eq_zero (fun g hg => E.other (show h ≠ g from
        fun h' => hh (h' ▸ hg)) _)]

theorem induction {P : A → Prop} (x : A) (hzero : P 0)
    (hadd : ∀ u v, P u → P v → P (u+v)) (hsingle : ∀ g b, P (E.term g b)) : P x := by
  classical
  obtain ⟨s,hs⟩ := E.finite x
  rw [← E.expand x s hs]
  exact Finset.sum_induction _ _ hadd hzero (fun _ _ => hsingle _ _)

theorem coeff_scalar (g : G) (b : H) (x : A) :
    E.coeff g (E.scalar b * x) = b * E.coeff g x := by
  induction x using E.induction with
  | hzero => simp
  | hadd u v hu hv => rw [mul_add, map_add, hu, hv, map_add, mul_add]
  | hsingle h y =>
    rw [E.scalar_term]
    by_cases h' : g = h
    · subst h; rw [E.same, E.same]
    · rw [E.other h', E.other h', mul_zero]

theorem coeff_mul_term (g h : G) (b : H) (x : A) :
    E.coeff (g+h) (E.term g b * x) =
      b * α.act g (E.coeff h x) * E.C g h := by
  induction x using E.induction with
  | hzero => simp
  | hadd u v hu hv =>
    rw [mul_add, map_add, hu, hv, map_add, map_add, mul_add, add_mul]
  | hsingle i t =>
    rw [E.mul]
    by_cases h' : h = i
    · subst i; rw [E.same, E.same]
    · rw [E.other (show g+h ≠ g+i from fun he => h' (add_left_cancel he)),
        E.other h', map_zero, mul_zero, zero_mul]

theorem coeff_mul_scalar (g : G) (b : H) (x : A) :
    E.coeff g (x * E.scalar b) = E.coeff g x * α.act g b := by
  induction x using E.induction with
  | hzero => simp
  | hadd u v hu hv => rw [add_mul, map_add, hu, hv, map_add, add_mul]
  | hsingle i t =>
    rw [E.term_scalar]
    by_cases h' : g = i
    · subst i; rw [E.same, E.same]
    · rw [E.other h', E.other h', zero_mul]

/-- Passing to the opposite ring changes both the order of the two indices
and the place at which the structure constant must be evaluated. -/
def opposite [Binary G] : Frame α Aᵐᵒᵖ where
  C g h := α.act (g+h) (E.C h g)
  C_zero g := by rw [E.zero_C, map_one]
  zero_C g := by rw [E.C_zero, map_one]
  coeff g := (α.act g).toAddEquiv.toAddMonoidHom.comp
    ((E.coeff g).comp opAddEquiv.symm.toAddMonoidHom)
  term g x := op (E.term g (α.act g x))
  ext := by
    intro x y h
    apply unop_injective
    apply E.ext
    exact fun g => (α.act g).injective (h g)
  finite x := by
    obtain ⟨s,hs⟩ := E.finite x.unop
    refine ⟨s, fun g hg => ?_⟩
    change α.act g (E.coeff g x.unop) = 0
    rw [hs g hg,map_zero]
  same g x := by
    change α.act g (E.coeff g (E.term g (α.act g x))) = x
    rw [E.same,α.twice]
  other := by
    intro g h hne x
    change α.act g (E.coeff g (E.term h (α.act h x))) = 0
    rw [E.other hne,map_zero]
  one := by rw [map_one,E.one,op_one]
  mul g h x y := by
    rw [← op_mul, E.mul, add_comm h g, map_mul, α.twice, map_mul]
    rw [show α.act (g+h) (α.act g y) = α.act h y by
      rw [add_comm g h, α.act_add, α.twice]]
    rw [add_comm g h, α.act_add h g x, mul_comm (α.act h y)]

@[simp] theorem op_C [Binary G] (g h : G) :
    E.opposite.C g h = α.act (g+h) (E.C h g) := rfl

@[simp] theorem op_scalar [Binary G] (x : H) :
    E.opposite.scalar x = op (E.scalar x) := by
  change op (E.term 0 (α.act 0 x)) = op (E.term 0 x)
  rw [α.act_zero]

end Frame
end RingResearch
