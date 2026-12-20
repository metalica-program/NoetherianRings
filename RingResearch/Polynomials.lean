module

public import RingResearch.Bits
public import RingResearch.Twisted
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public section


/-!
# Two sets of indeterminates

The variables y_g separate the components after localization. The outer
polynomial variables keep the ring a domain. Shifts permute only the y_g.
-/

namespace RingResearch.Model

noncomputable section
open MvPolynomial

abbrev Inner := MvPolynomial Bits ℚ
abbrev B := MvPolynomial ℕ Inner

def shift (g : Bits) : Bits ≃ Bits where
  toFun h := h+g
  invFun h := h+g
  left_inv h := by change h + g + g = h; rw [add_assoc, Binary.twice,add_zero]
  right_inv h := by change h + g + g = h; rw [add_assoc, Binary.twice,add_zero]

def innerAct (g : Bits) := (renameEquiv ℚ (shift g)).toRingEquiv

theorem innerAct_zero : innerAct 0 = RingEquiv.refl Inner := by
  have he : shift 0 = Equiv.refl _ := Equiv.ext fun h => add_zero h
  rw [innerAct,he,renameEquiv_refl]
  rfl

theorem innerAct_add (g h : Bits) :
    innerAct (g+h) = (innerAct h).trans (innerAct g) := by
  have he : shift (g+h) = (shift h).trans (shift g) := by
    apply Equiv.ext
    intro i
    change i+(g+h) = i+h+g
    rw [add_comm g h,add_assoc]
  rw [innerAct,he,← renameEquiv_trans]
  rfl

def ρ : Action Bits B where
  act g := mapEquiv ℕ (innerAct g)
  act_zero x := by rw [innerAct_zero,mapEquiv_refl]; rfl
  act_add g h x := by rw [innerAct_add,← mapEquiv_trans]; rfl

def y (g : Bits) : B := C (X g)

theorem shift_y (g h : Bits) : ρ.act g (y h) = y (g+h) := by
  change mapEquiv ℕ (innerAct g) (C (X h)) = C (X (g+h))
  rw [mapEquiv_apply,map_C]
  change C (rename (shift g) (X h : Inner)) = C (X (g+h))
  rw [rename_X,add_comm g h]
  rfl

variable {P : Type} [PartialOrder P] (p : Listing P)

def dist (z w : Bits) : ℕ := p.d z.level w.level

def excess (g h z : Bits) : ℕ :=
  dist p z (z+g) + dist p (z+g) (z+g+h) - dist p z (z+g+h)

theorem excess_add (g h z : Bits) :
    excess p g h z + dist p z (z+g+h) =
      dist p z (z+g) + dist p (z+g) (z+g+h) :=
  Nat.sub_add_cancel (p.triangle _ _ _)

theorem level_strict {u v : Bits} (h : v.level < u.level) :
    (u+v).level = u.level := by
  have hh := Bits.max_add (u+v) v
  rw [add_assoc,Binary.twice,add_zero] at hh
  have hh' := Bits.max_add u v
  omega

theorem excess_support (g h z : Bits) (he : excess p g h z ≠ 0) :
    z.level ≤ max g.level h.level := by
  by_contra! ht
  have h₁ := level_strict (lt_of_le_of_lt (le_max_left _ _) ht)
  have h₂ := level_strict (show h.level < (z+g).level by
    rw [h₁]; exact lt_of_le_of_lt (le_max_right _ _) ht)
  apply he
  simp only [excess,dist,h₂,h₁,p.d_self,Nat.zero_add,Nat.sub_self]

def power (g h : Bits) : Bits →₀ ℕ :=
  Finsupp.onFinset (Bits.finite (max g.level h.level)).toFinset (excess p g h)
    (fun z hz => (Bits.finite _).mem_toFinset.mpr (excess_support p g h z hz))

theorem power_apply (g h z : Bits) : power p g h z = excess p g h z := rfl

theorem power_zero (g : Bits) : power p 0 g = 0 := by
  ext z
  simp [power_apply,excess,dist]

theorem zero_power (g : Bits) : power p g 0 = 0 := by
  ext z
  simp [power_apply,excess,dist]

theorem power_assoc (g h k : Bits) :
    power p g h + power p (g+h) k =
      Finsupp.mapDomain (shift g) (power p h k) + power p g (h+k) := by
  ext z
  rw [Finsupp.add_apply,Finsupp.add_apply,← Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.equivMapDomain_apply]
  change excess p g h z + excess p (g+h) k z = excess p h k (z+g) + excess p g (h+k) z
  have h₁ := excess_add p g h z
  have h₂ := excess_add p (g+h) k z
  have h₃ := excess_add p h k (z+g)
  have h₄ := excess_add p g (h+k) z
  simp only [← add_assoc] at h₁ h₂ h₃ h₄ ⊢
  omega

def factor (g h : Bits) : B := monomial (Bits.carry g h) (monomial (power p g h) 1)

theorem factor_ne (g h : Bits) : factor p g h ≠ 0 := by
  simp [factor,monomial_eq_zero]

theorem factor_zero (g : Bits) : factor p 0 g = 1 := by
  rw [factor,Bits.carry_zero,power_zero,monomial_zero',monomial_zero',map_one,map_one]

theorem zero_factor (g : Bits) : factor p g 0 = 1 := by
  rw [factor,Bits.zero_carry,zero_power,monomial_zero',monomial_zero',map_one,map_one]

theorem shift_factor (g h k : Bits) :
    ρ.act g (factor p h k) =
      monomial (Bits.carry h k) (monomial (Finsupp.mapDomain (shift g) (power p h k)) 1) := by
  change mapEquiv ℕ (innerAct g) (factor p h k) = _
  rw [factor,mapEquiv_apply,map_monomial]
  exact congrArg (monomial (Bits.carry h k)) (rename_monomial (shift g) _ (1 : ℚ))

theorem factor_assoc (g h k : Bits) :
    factor p g h * factor p (g+h) k = ρ.act g (factor p h k) * factor p g (h+k) := by
  rw [shift_factor]
  simp only [factor, monomial_mul_monomial, Bits.carry_assoc, power_assoc,one_mul]

theorem root_monomial (z : Bits) (u : Exps) (f : Inner) :
    y z ∣ monomial u f ↔ X z ∣ f := by
  classical
  rw [y,C_dvd_iff_dvd_coeff]
  constructor
  · intro h
    simpa only [coeff_monomial,ite_true] using h u
  · intro h i
    rw [coeff_monomial]
    split
    · exact h
    · exact dvd_zero _

theorem vanish (z g h : Bits) :
    (¬y z ∣ factor p g h) ↔
    p.d z.level (z+g).level + p.d (z+g).level (z+g+h).level =
      p.d z.level (z+g+h).level := by
  rw [factor, root_monomial, X_dvd_monomial, power_apply]
  simp only [one_ne_zero,false_or,not_not]
  have he := excess_add p g h z
  unfold dist at he
  omega

end
end RingResearch.Model
