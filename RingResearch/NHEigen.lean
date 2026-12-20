module

public import RingResearch.NHNoether
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Separating monomial eigenvectors in invariant quotients
-/

namespace RingResearch.Height

variable {H k ι : Type} [CommRing H] [Field k] [Algebra k H] {σ : RingAut H}

structure Separates (k : Type) [Field k] {H : Type} [CommRing H] [Algebra k H]
    (σ : RingAut H) : Prop where
  fixed : ∀ c, σ (algebraMap k H c) = algebraMap k H c
  split : ∀ J : Ideal H, J ≠ ⊤ → (∀ z ∈ J, σ z ∈ J) →
    ∀ x, σ x - x ∈ J → ∃ t ∉ J, ∃ c : k, t * (x - algebraMap k H c) ∈ J

structure Diagonal (k ι : Type) [Field k] {H : Type} [CommRing H] [Algebra k H]
    (σ : RingAut H) where
  e : ι → H
  weight : ι → k
  distinct : Function.Injective weight
  nonzero : ∀ i, weight i ≠ 0
  fixed : ∀ c, σ (algebraMap k H c) = algebraMap k H c
  action : ∀ i, σ (e i) = algebraMap k H (weight i) * e i
  fraction : ∀ x : H, ∃ (s : Finset ι) (u v : ι → k),
    IsUnit (∑ i ∈ s, algebraMap k H (u i) * e i) ∧
    (∑ i ∈ s, algebraMap k H (u i) * e i) * x = ∑ i ∈ s, algebraMap k H (v i) * e i

theorem cancel_unit {T : Type} [Ring T] {a b : T} (J : Ideal T)
    (ha : IsUnit a) (hm : a * b ∈ J) : b ∈ J := by
  obtain ⟨v,hv⟩ := ha.exists_left_inv
  have h := J.mul_mem_left v hm
  rwa [← mul_assoc,hv,one_mul] at h

namespace Diagonal

variable (D : Diagonal k ι σ)

def inverse : Diagonal k ι σ⁻¹ where
  e := D.e
  weight i := (D.weight i)⁻¹
  distinct := inv_injective.comp D.distinct
  nonzero i := inv_ne_zero (D.nonzero i)
  fixed c := by
    apply σ.injective
    rw [RingAut.inv_apply,RingEquiv.apply_symm_apply,D.fixed]
  action i := by
    apply σ.injective
    rw [RingAut.inv_apply,RingEquiv.apply_symm_apply,map_mul,D.fixed,D.action,
      ← mul_assoc,← map_mul,inv_mul_cancel₀ (D.nonzero i),map_one,one_mul]
  fraction := D.fraction

local notation "a₀" => algebraMap k H

theorem isolate (J : Ideal H) (hJ : ∀ z ∈ J, σ z ∈ J)
    (s : Finset ι) (f : ι → H)
    (he : ∀ i ∈ s, σ (f i) - a₀ (D.weight i) * f i ∈ J)
    (hs : ∑ i ∈ s, f i ∈ J) : ∀ i ∈ s, f i ∈ J := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => exact fun i hi => (Finset.notMem_empty i hi).elim
  | @insert i s hi ih =>
    let g (j : ι) := a₀ (D.weight j - D.weight i) * f j
    have h₁ : (∑ j ∈ insert i s, (σ (f j) - a₀ (D.weight j) * f j)) ∈ J :=
      J.sum_mem he
    rw [Finset.sum_sub_distrib,← map_sum] at h₁
    have h₂ := (J.sub_mem_iff_right (hJ _ hs)).mp h₁
    have h₃ : (∑ j ∈ insert i s, g j) ∈ J := by
      simp only [g,map_sub,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
      exact J.sub_mem h₂ (J.mul_mem_left _ hs)
    have gi : g i = 0 := by simp [g]
    rw [Finset.sum_insert hi,gi,zero_add] at h₃
    have h₄ (j) (hj : j ∈ s) : σ (g j) - a₀ (D.weight j) * g j ∈ J := by
      have h := J.mul_mem_left (a₀ (D.weight j - D.weight i))
        (he j (Finset.mem_insert_of_mem hj))
      unfold g
      rw [map_mul,D.fixed,mul_left_comm (a₀ (D.weight j)),← mul_sub]
      exact h
    have h₅ (j) (hj : j ∈ s) : f j ∈ J := by
      have ne : D.weight j - D.weight i ≠ 0 :=
        sub_ne_zero.mpr fun h => hi (D.distinct h ▸ hj)
      exact cancel_unit J ((isUnit_iff_ne_zero.mpr ne).map a₀) (ih g h₄ h₃ j hj)
    rw [Finset.sum_insert hi] at hs
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (J.add_mem_iff_left (J.sum_mem h₅)).mp hs
    · exact h₅ j hj

include D in
theorem sep : Separates k σ where
  fixed := D.fixed
  split := by
    intro J hn hJ x hx
    obtain ⟨s,u,v,hu,hv⟩ := D.fraction x
    let f (i : ι) := a₀ (u i) * D.e i * x - a₀ (v i) * D.e i
    have hsum : ∑ i ∈ s, f i ∈ J := by
      simp only [f,Finset.sum_sub_distrib,← Finset.sum_mul,hv,sub_self]
      exact J.zero_mem
    have he (i) (_ : i ∈ s) : σ (f i) - a₀ (D.weight i) * f i ∈ J := by
      have heq : σ (f i) - a₀ (D.weight i) * f i =
          (a₀ (D.weight i) * a₀ (u i) * D.e i) * (σ x - x) := by
        unfold f
        rw [map_sub,map_mul,map_mul,map_mul,D.fixed,D.fixed,D.action]
        ring
      rw [heq]
      exact J.mul_mem_left _ hx
    have hn' : ¬ ∀ i ∈ s, a₀ (u i) * D.e i ∈ J :=
      fun h => hn (J.eq_top_of_isUnit_mem (J.sum_mem h) hu)
    obtain ⟨i,hi⟩ := not_forall.mp hn'
    obtain ⟨hi,hne⟩ := not_imp.mp hi
    have hne' : u i ≠ 0 := fun h => hne (by rw [h,map_zero,zero_mul]; exact J.zero_mem)
    refine ⟨a₀ (u i) * D.e i,hne,v i / u i,?_⟩
    have hq : a₀ (u i) * D.e i * a₀ (v i / u i) = a₀ (v i) * D.e i := by
      rw [mul_right_comm,← map_mul,mul_div_cancel₀ _ hne']
    rw [mul_sub,hq]
    exact D.isolate J hJ s f he hsum i hi

end Diagonal
end RingResearch.Height
