module

public import RingResearch.Polynomials
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section


/-!
# The multiplicative set avoiding all the selected variables
-/

namespace RingResearch.Model
noncomputable section
open MvPolynomial

theorem y_ne (g : Bits) : y g ≠ 0 := by
  rw [y,ne_eq,map_eq_zero_iff _ (C_injective _ _)]
  exact X_ne_zero _

theorem distinct {g h : Bits} (hgh : g ≠ h) : ¬y g ∣ y h := by
  intro he
  have hd := (C_dvd_iff_dvd_coeff (X g) (y h)).mp he 0
  rw [y,coeff_C,ite_eq_left rfl] at hd
  exact hgh (X_dvd_X.mp hd)

theorem prime_y (g : Bits) : Prime (y g) := by
  let I : Ideal Inner := Ideal.span {X g}
  have hi : I.IsPrime := (Ideal.span_singleton_prime (X_ne_zero g)).mpr prime_X
  let q := Ideal.Quotient.mk I
  have hq (r : Inner) : q r = 0 ↔ X g ∣ r :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hd (v : B) : y g ∣ v ↔ MvPolynomial.map q v = 0 :=
    C_dvd_iff_map_hom_eq_zero _ _ hq _
  refine ⟨y_ne g, ?_, ?_⟩
  · intro hu
    have h := (hd 1).mp hu.dvd
    rw [map_one] at h
    exact one_ne_zero h
  · intro a b h
    rw [hd,map_mul,mul_eq_zero] at h
    exact Or.imp (hd a).mpr (hd b).mpr h

def S : Submonoid B where
  carrier := {p | ∀ g, ¬y g ∣ p}
  one_mem' g := (prime_y g).not_dvd_one
  mul_mem' := fun {_ _} hu hv g h => ((prime_y g).dvd_or_dvd h).elim (hu g) (hv g)

theorem mem_S {u : B} : u ∈ S ↔ ∀ g, ¬y g ∣ u := Iff.rfl

theorem disjoint (u : S) (g : Bits) : ¬y g ∣ u.val := mem_S.mp u.property g

theorem shift_mem (g : Bits) {u : B} (hu : u ∈ S) : ρ.act g u ∈ S := by
  intro h hd
  have he := (ρ.dvd_iff g _ _).mpr hd
  rw [shift_y,ρ.twice] at he
  exact mem_S.mp hu _ he

theorem shift_set (g : Bits) : S.map (ρ.act g).toMonoidHom = S := by
  apply SetLike.ext
  intro u
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact shift_mem g ha
  · exact fun h => ⟨ρ.act g u,shift_mem g h, ρ.twice _ _⟩

/-- If a polynomial does not vanish modulo a selected variable, it has a
congruent representative in S. Put the correction in a fresh outer monomial. -/
theorem repair (g : Bits) (f : B) (hf : ¬y g ∣ f) :
    ∃ u : S, y g ∣ u.val - f := by
  classical
  obtain ⟨d,hd⟩ := Infinite.exists_notMem_finset f.support
  let q : B := monomial d (X g)
  have hq : y g ∣ q := (root_monomial _ _ _).mpr dvd_rfl
  have hs : f + q ∈ S := by
    intro h he
    by_cases hh : h = g
    · subst h; exact hf ((dvd_add_left hq).mp he)
    have hc := (C_dvd_iff_dvd_coeff _ _).mp he d
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,notMem_support_iff.mp hd,zero_add] at hc
    change X h ∣ (monomial d (X g) : B).coeff d at hc
    rw [coeff_monomial,ite_eq_left rfl] at hc
    exact hh (X_dvd_X.mp hc)
  exact ⟨⟨f+q,hs⟩,by change y g ∣ f+q-f; rw [add_sub_cancel_left]; exact hq⟩

/-- Each time a selected variable is removed, the total degree of a fixed
nonzero inner coefficient strictly decreases. -/
theorem extract_factors (d : Exps) (f : B) (hf : f.coeff d ≠ 0) :
    ∃ u : S, ∃ l : List Bits, f = u.val * (l.map y).prod := by
  by_cases hs : f ∈ S
  · exact ⟨⟨f,hs⟩,[],(mul_one _).symm⟩
  rw [mem_S] at hs
  push Not at hs
  obtain ⟨g,v,rfl⟩ := hs
  have he : (y g * v).coeff d = X g * v.coeff d := coeff_C_mul _ _ _
  have hv : v.coeff d ≠ 0 := fun h => hf (by rw [he,h,mul_zero])
  obtain ⟨u,l,hl⟩ := extract_factors d v hv
  refine ⟨u,g :: l,?_⟩
  rw [List.map_cons, List.prod_cons,hl,mul_left_comm]
termination_by (f.coeff d).totalDegree
decreasing_by
  subst f
  rw [he,totalDegree_mul_of_isDomain (X_ne_zero g) hv,totalDegree_X]
  omega

theorem factors (f : B) (hf : f ≠ 0) :
    ∃ u : S, ∃ l : List Bits, f = u.val * (l.map y).prod := by
  obtain ⟨d,hd⟩ := Finset.nonempty_iff_ne_empty.mpr
    (show f.support ≠ ∅ from fun h => hf (support_eq_empty.mp h))
  exact extract_factors d f (mem_support_iff.mp hd)

end
end RingResearch.Model
