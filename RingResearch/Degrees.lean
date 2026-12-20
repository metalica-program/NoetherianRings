module

public import RingResearch.Localization
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

@[expose] public section


namespace RingResearch.Model
noncomputable section
open MvPolynomial MonomialOrder

def mon : MonomialOrder.{0,0} ℕ := @MonomialOrder.lex ℕ (inferInstanceAs (LinearOrder ℕᵒᵈ))
    (inferInstanceAs (WellFoundedGT ℕᵒᵈ))

/-!
The degree is doubled to avoid fractions. Distinct group components
have different binary remainders. The rank of a product of two nonzero
terms is the sum of their ranks.
-/

def rank (g : Bits) (f : B) : mon.syn :=
  mon.toSyn (mon.degree f + mon.degree f + Bits.bit g)

theorem separates {g h : Bits} {f v : B} (he : rank g f = rank h v) : g = h :=
  Bits.degree_separates (mon.toSyn.injective he)

theorem rank_lt {g : Bits} {f v : B} (h : rank g f < rank g v) :
    mon.toSyn (mon.degree f) < mon.toSyn (mon.degree v) := by
  simp only [rank,map_add] at h
  exact lt_of_not_ge fun he => h.not_ge (add_le_add (add_le_add he he) le_rfl)

theorem deg_act (g : Bits) (f : B) : mon.degree (ρ.act g f) = mon.degree f := by
  have hs : (ρ.act g f).support = f.support :=
    support_map_of_injective f (f := (innerAct g).toRingHom) (innerAct g).injective
  apply mon.toSyn.injective
  apply le_antisymm
  · rw [degree_le_iff, hs, ← degree_le_iff]
  · rw [degree_le_iff, ← hs, ← degree_le_iff]

theorem act_ne (g : Bits) {f : B} (hf : f ≠ 0) : ρ.act g f ≠ 0 :=
  fun h => hf ((ρ.act g).injective (h.trans (map_zero _).symm))

variable {P : Type} [PartialOrder P] (p : Listing P)

theorem deg_factor (g h : Bits) : mon.degree (factor p g h) = Bits.carry g h := by
  classical
  rw [factor,degree_monomial,ite_eq_right (by simp [monomial_eq_zero])]

def product (g h : Bits) (f v : B) := f * ρ.act g v * factor p g h

theorem product_ne (g h : Bits) {f v : B} (hf : f ≠ 0) (hv : v ≠ 0) :
    product p g h f v ≠ 0 :=
  mul_ne_zero (mul_ne_zero hf (act_ne g hv)) (factor_ne p g h)

theorem rank_product (g h : Bits) {f v : B} (hf : f ≠ 0) (hv : v ≠ 0) :
    rank (g+h) (product p g h f v) = rank g f + rank h v := by
  unfold rank product
  rw [degree_mul (mul_ne_zero hf (act_ne g hv)) (factor_ne p g h),
      degree_mul hf (act_ne g hv),deg_act,deg_factor,← map_add]
  congr 1
  calc
    _ = (mon.degree f + mon.degree f) + (mon.degree v + mon.degree v) +
      (Bits.bit (g+h) + (Bits.carry g h + Bits.carry g h)) := by ac_rfl
    _ = _ := by rw [← Bits.carry_id]; ac_rfl

/-- Polynomial coefficient at component k of a single term product. -/
def part (k : Bits) (f v : Bits → B) (i : Bits × Bits) : B :=
  if k = i.1+i.2 then product p i.1 i.2 (f i.1) (v i.2) else 0

theorem unique_peak {s : Finset Bits} {f : Bits → B} (hne : s.Nonempty) :
    ∃ i ∈ s, ∀ g ∈ s, g ≠ i → rank g (f g) < rank i (f i) := by
  obtain ⟨i,hi,h⟩ := Finset.exists_max_image s (fun g => rank g (f g)) hne
  exact ⟨i,hi,fun g hg hgi => lt_of_le_of_ne (h g hg) (fun he => hgi (separates he))⟩

theorem survives {s t : Finset Bits} (hs : s.Nonempty) (ht : t.Nonempty)
    {f v : Bits → B} (hf : ∀ g ∈ s, f g ≠ 0) (hv : ∀ h ∈ t, v h ≠ 0) :
    ∃ k : Bits, (∑ i ∈ s ×ˢ t, part p k f v i) ≠ 0 := by
  classical
  obtain ⟨g,hg,hg'⟩ := unique_peak (f := f) hs
  obtain ⟨h,hh,hh'⟩ := unique_peak (f := v) ht
  let k := g+h
  let w := product p g h (f g) (v h)
  have hw : w ≠ 0 := product_ne p g h (hf _ hg) (hv _ hh)
  have hkw : part p k f v (g,h) = w := ite_eq_left rfl
  have hzero (i : Bits × Bits) (hi : i ∈ s ×ˢ t) (hi' : i ≠ (g,h)) :
      (part p k f v i).coeff (mon.degree w) = 0 := by
    obtain ⟨r,q⟩ := i
    obtain ⟨hr,hq⟩ := Finset.mem_product.mp hi
    change r ∈ s at hr
    change q ∈ t at hq
    by_cases he : k = r+q
    · have hlt : rank r (f r) + rank q (v q) < rank g (f g) + rank h (v h) := by
        by_cases he' : r = g
        · subst r
          exact add_lt_add_of_le_of_lt le_rfl (hh' _ hq (fun h' => hi' (by rw [h'])))
        have hle : rank q (v q) ≤ rank h (v h) := by
          by_cases h' : q = h
          · rw [h']
          · exact (hh' _ hq h').le
        exact add_lt_add_of_lt_of_le (hg' _ hr he') hle
      have hfinal : rank k (part p k f v (r,q)) < rank k w := by
        have h₁ := rank_product p r q (hf _ hr) (hv _ hq)
        have h₂ := rank_product p g h (hf _ hg) (hv _ hh)
        have hpart : part p k f v (r,q) = product p r q (f r) (v q) := ite_eq_left he
        rw [← he] at h₁
        rw [hpart,h₁]
        exact hlt.trans_eq h₂.symm
      exact coeff_eq_zero_of_lt (rank_lt hfinal)
    · have hpart : part p k f v (r,q) = 0 := ite_eq_right he
      rw [hpart,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  refine ⟨k, fun hz => ?_⟩
  have hcoeff := congrArg (fun u : B => u.coeff (mon.degree w)) hz
  change (∑ i ∈ s ×ˢ t, part p k f v i).coeff (mon.degree w) = (0 : B).coeff (mon.degree w) at hcoeff
  rw [coeff_sum,Finset.sum_eq_single_of_mem (g,h) (Finset.mem_product.mpr ⟨hg,hh⟩)
    hzero,hkw,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at hcoeff
  exact (coeff_degree_ne_zero_iff.mpr hw) hcoeff

end
end RingResearch.Model
