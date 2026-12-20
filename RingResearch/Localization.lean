module

public import RingResearch.Divisors
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section


/-!
# The localized coefficient ring
-/

namespace RingResearch.Model
noncomputable section

abbrev H := Localization S

def inc : B →+* H := algebraMap B H

theorem valid : S ≤ nonZeroDivisors B := by
  intro x hx
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  exact fun he => mem_S.mp hx 0 (he.symm ▸ dvd_zero _)

instance : IsDomain H := IsLocalization.isDomain_of_le_nonZeroDivisors H valid

theorem inj : Function.Injective inc := IsLocalization.injective H valid

theorem unit (u : S) : IsUnit (inc u.val) := IsLocalization.map_units H u

theorem denom (x : H) : ∃ f : B, ∃ u : S, x * inc u.val = inc f := by
  obtain ⟨⟨f,u⟩,he⟩ := IsLocalization.surj S x
  exact ⟨f,u,he⟩

theorem repr (x : H) : ∃ f : B, ∃ u : H, IsUnit u ∧ x = u * inc f := by
  obtain ⟨f,s,hs⟩ := denom x
  obtain ⟨u,hu⟩ := (unit s).exists_left_inv
  have hunit : IsUnit u := (IsUnit.mul_iff.mp (hu.symm ▸ isUnit_one)).1
  refine ⟨f,u,hunit,?_⟩
  rw [← hs,mul_left_comm,hu,mul_one]

theorem div_inc (g : Bits) (f : B) : inc (y g) ∣ inc f ↔ y g ∣ f := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨v,s,h⟩ := denom x
    have he : f * s.val = y g * v := by
      apply inj
      rw [map_mul,hx,mul_assoc,h,map_mul]
    exact ((prime_y _).dvd_or_dvd (show y g ∣ f * s.val from ⟨v,he⟩)).resolve_right (disjoint s g)
  · exact fun h => map_dvd _ h

theorem prime_inc (g : Bits) : Prime (inc (y g)) := by
  have hn : inc (y g) ≠ 0 := fun h => y_ne g (inj (h.trans (map_zero _).symm))
  refine ⟨hn,?_,?_⟩
  · intro hu
    exact (prime_y _).not_dvd_one ((div_inc g 1).mp (by rw [map_one]; exact hu.dvd))
  · intro x z h
    obtain ⟨f,u,hu,rfl⟩ := repr x
    obtain ⟨w,v,hv,rfl⟩ := repr z
    rw [mul_mul_mul_comm, (hu.mul hv).dvd_mul_left, ← map_mul, div_inc] at h
    rw [hu.dvd_mul_left,hv.dvd_mul_left,div_inc,div_inc]
    exact (prime_y g).dvd_or_dvd h

theorem residue (g : Bits) (x : H) (h : ¬inc (y g) ∣ x) :
    ∃ w, inc (y g) ∣ 1 - w*x := by
  obtain ⟨f,u,hu,rfl⟩ := repr x
  rw [hu.dvd_mul_left,div_inc] at h
  obtain ⟨s,hs⟩ := repair g f h
  obtain ⟨w,hw⟩ := (hu.mul (unit s)).exists_left_inv
  refine ⟨w,?_⟩
  have he : 1 - w * (u * inc f) = w * (u * inc (s.val - f)) := by
    rw [map_sub, mul_sub u (inc s.val) (inc f), mul_sub w (u * inc s.val) (u * inc f),hw]
  rw [he]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (map_dvd inc hs) _) _

def transport (g : Bits) : H ≃+* H :=
  IsLocalization.ringEquivOfRingEquiv H H (ρ.act g) (shift_set g)

theorem transport_inc (g : Bits) (f : B) : transport g (inc f) = inc (ρ.act g f) :=
  IsLocalization.ringEquivOfRingEquiv_eq (shift_set g) f

theorem hom_ext {f g : H →+* H} (h : ∀ b, f (inc b) = g (inc b)) : f = g :=
  IsLocalization.ringHom_ext S (RingHom.ext h)

def action : Action Bits H where
  act := transport
  act_zero x := by
    have h : (transport 0).toRingHom = RingHom.id H := by
      apply hom_ext
      intro b
      change transport 0 (inc b) = inc b
      rw [transport_inc,ρ.act_zero]
    exact DFunLike.congr_fun h x
  act_add g h x := by
    have he : (transport (g+h)).toRingHom =
        (transport g).toRingHom.comp (transport h).toRingHom := by
      apply hom_ext
      intro b
      change transport (g+h) (inc b) = transport g (transport h (inc b))
      rw [transport_inc,transport_inc,transport_inc,ρ.act_add]
    exact DFunLike.congr_fun he x

theorem act_inc (g : Bits) (f : B) : action.act g (inc f) = inc (ρ.act g f) :=
  transport_inc _ _

def roots : Roots action where
  c g := inc (y g)
  prime := prime_inc
  shift g h := by rw [act_inc,shift_y]
  distinct := fun {g h} he hd => distinct he ((div_inc g (y h)).mp hd)
  residue := residue
  factor x hx := by
    obtain ⟨f,u,hu,rfl⟩ := repr x
    have hf : f ≠ 0 := fun he => hx (by rw [he,map_zero,mul_zero])
    obtain ⟨s,l,hl⟩ := factors f hf
    refine ⟨u*inc s.val,hu.mul (unit s),l,?_⟩
    rw [hl,map_mul,map_list_prod,List.map_map,mul_assoc]
    rfl

variable {P : Type} [PartialOrder P] (p : Listing P)

def twisted : Twist action where
  C g h := inc (factor p g h)
  C_zero g := by rw [factor_zero,map_one]
  zero_C g := by rw [zero_factor,map_one]
  cocycle g h k := by
    rw [act_inc,← map_mul,← map_mul,factor_assoc]

abbrev RingOf := (twisted p).Algebra

theorem law : (twisted p).frame.Geodesic roots Bits.levels p := by
  intro z g h
  change (¬inc (y z) ∣ inc (factor p g h)) ↔ _
  rw [div_inc]
  exact vanish p z g h

end
end RingResearch.Model
