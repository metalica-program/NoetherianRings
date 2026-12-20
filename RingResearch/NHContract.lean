module

public import RingResearch.NHAnswer

@[expose] public section


/-!
# Ordinary primality after contraction to the diagonal coefficient ring

Separate all monomials of a polynomial in an invariant ideal. Remove terms in
that ideal from both factors before choosing a surviving term of their product.
No commutative prime property of the contraction is assumed.
-/

namespace RingResearch.Height.Nagata
open MvPolynomial

local notation "τ" => σ u u_ne
local notation "κ" => algebraMap K (H K)

theorem isolate_mono (I : Ideal (H K)) (hi : Invariant τ I)
    (p : B K) (hp : inc p ∈ I) (d : Exp) (hd : d ∈ p.support) : mono K d ∈ I := by
  let D := diagonal u u_ne w_inj w_ne
  let f (i : Exp) := κ (p.coeff i) * mono K i
  have hm : ∑ i ∈ p.support, f i ∈ I := by
    unfold f
    rw [repr p p.support (by rfl)]
    exact hp
  have he (i : Exp) (_ : i ∈ p.support) : τ (f i) - κ (D.weight i) * f i ∈ I := by
    change τ (κ _ * mono K i) - κ (wt u i) * (κ _ * mono K i) ∈ I
    rw [map_mul,fixed,action,mul_left_comm,sub_self]
    exact I.zero_mem
  exact cancel_unit I ((isUnit_iff_ne_zero.mpr (mem_support_iff.mp hd)).map κ)
    (D.isolate I (fun z hz => (hi z).mpr hz) p.support f he hm d hd)

theorem reduced_poly (I : Ideal (H K)) (p : B K) (hp : inc p ∉ I) :
    ∃ q : B K, q ≠ 0 ∧ inc p - inc q ∈ I ∧ ∀ i ∈ q.support, mono K i ∉ I := by
  classical
  let F := p.support.filter (fun i => mono K i ∈ I)
  let G := p.support.filter (fun i => mono K i ∉ I)
  let f (i : Exp) := monomial i (p.coeff i)
  let q := ∑ i ∈ G, f i
  have he : (∑ i ∈ F, f i) + q = p :=
    (Finset.sum_filter_add_sum_filter_not p.support (fun i => mono K i ∈ I) f).trans p.as_sum.symm
  have hm : inc p - inc q ∈ I := by
    rw [← map_sub,← eq_sub_of_add_eq he,map_sum]
    apply I.sum_mem
    intro i hi
    have h := I.mul_mem_left (κ (p.coeff i)) (Finset.mem_filter.mp hi).2
    simpa only [base,mono,← map_mul,C_mul_monomial,mul_one] using h
  refine ⟨q,fun h => hp (by simpa only [h,map_zero,sub_zero] using hm),hm,?_⟩
  intro i hi
  by_contra hin
  apply mem_support_iff.mp hi
  unfold q
  rw [coeff_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have ne : j ≠ i := by
    rintro rfl
    exact (Finset.mem_filter.mp hj).2 hin
  unfold f
  rw [coeff_monomial,ite_eq_right ne]

theorem product_survives (I : Ideal (H K)) (hi : Invariant τ I)
    (nonzero : ∀ i j : Exp, mono K i ∉ I → mono K j ∉ I → mono K (i+j) ∉ I)
    (p q : B K) (hp : inc p ∉ I) (hq : inc q ∉ I) : inc p * inc q ∉ I := by
  classical
  obtain ⟨a,ha,hpa,sa⟩ := reduced_poly I p hp
  obtain ⟨b,hb,hqb,sb⟩ := reduced_poly I q hq
  intro h
  have h' : inc (a*b) ∈ I := by
    rw [map_mul]
    have h₁ := I.sub_mem h (I.mul_mem_right (inc q) hpa)
    rw [sub_mul,sub_sub_cancel] at h₁
    have h₂ := I.sub_mem h₁ (I.mul_mem_left (inc a) hqb)
    rwa [mul_sub,sub_sub_cancel] at h₂
  obtain ⟨d,hd⟩ := Finset.nonempty_iff_ne_empty.mpr
    (mt support_eq_empty.mp (mul_ne_zero ha hb))
  obtain ⟨i,h₁,j,h₂,rfl⟩ := Finset.mem_add.mp (support_mul a b hd)
  exact nonzero i j (sa _ h₁) (sb _ h₂) (isolate_mono I hi _ h' _ hd)

variable {T : Type} [Ring T] (E : Poly τ T) (J : Ideal T) [J.IsTwoSided]

theorem eigen_pow (i : Exp) (n : ℕ) : (τ^n) (mono K i) = κ ((wt u i)^n) * mono K i := by
  induction n with
  | zero => rw [pow_zero,pow_zero,map_one,one_mul,RingAut.one_apply]
  | succ n ih =>
    rw [pow_succ' τ,RingAut.mul_apply,ih,map_mul,fixed,action,pow_succ,map_mul,mul_assoc]

theorem prime_contract (hn : J ≠ ⊤)
    (hp : ∀ x y : T, (∀ t : T, x * t * y ∈ J) → x ∈ J ∨ y ∈ J)
    (hi : Invariant τ (J.comap E.C)) : (J.comap E.C).IsPrime := by
  let I := J.comap E.C
  have nz (i j : Exp) (h₁ : mono K i ∉ I) (h₂ : mono K j ∉ I)
      (hm : mono K (i+j) ∈ I) : False := by
    have h : E.C (mono K i * mono K j) ∈ J := by
      rw [mono,mono,← map_mul,monomial_mul_monomial,one_mul]
      exact hm
    refine (hp (E.C (mono K i)) (E.C (mono K j)) ?_).elim h₁ h₂
    intro t
    induction t using E.induction with
    | hz => simp
    | ha x y hx hy => rw [mul_add,add_mul]; exact J.add_mem hx hy
    | ht n a =>
      rw [E.C_term,show E.C (mono K j) = E.term 0 (mono K j) from rfl,
        E.mul,Nat.add_zero,eigen_pow,E.term_eq]
      apply J.mul_mem_right
      rw [show mono K i * a * (κ (wt u j ^ n) * mono K j) =
        a * κ (wt u j ^ n) * (mono K i * mono K j) by ring,map_mul]
      exact J.mul_mem_left _ h
  constructor
  · apply (J.comap E.C).ne_top_iff_one.mpr
    change E.C 1 ∉ J
    rw [map_one]
    exact J.ne_top_iff_one.mp hn
  intro x y h
  by_contra! bad
  obtain ⟨p,s,hs⟩ := denom x
  obtain ⟨q,t,ht⟩ := denom y
  have h₁ : inc p ∉ I := fun he => bad.1 (cancel_unit I (unit s)
    (by rw [mul_comm,hs]; exact he))
  have h₂ : inc q ∉ I := fun he => bad.2 (cancel_unit I (unit t)
    (by rw [mul_comm,ht]; exact he))
  apply product_survives I hi nz _ _ h₁ h₂
  rw [← hs,← ht,mul_mul_mul_comm]
  exact I.mul_mem_right _ h

end RingResearch.Height.Nagata
