module

public import RingResearch.NHAnswer

@[expose] public section


/-!
# Separation by degree in an ordinary prime factor of a skew polynomial ring

The prime hypothesis uses x T y ⊆ J. Cancellation below is only applied to
elements proved normal on the appropriate side.
-/

namespace RingResearch.Height.Poly

variable {H T k : Type} [CommRing H] [Ring T] [Field k] [Algebra k H] {σ : RingAut H}
variable (E : Poly σ T) (J : Ideal T) [J.IsTwoSided]

private theorem shift_right (t : T) : ∃ s : T, t * E.X = E.X * s := by
  induction t using E.induction with
  | hz => exact ⟨0,by simp⟩
  | ha t v ht hv =>
    obtain ⟨a,ha⟩ := ht
    obtain ⟨b,hb⟩ := hv
    exact ⟨a+b,by rw [add_mul,ha,hb,mul_add]⟩
  | ht i a =>
    refine ⟨E.term i (σ.symm a),?_⟩
    rw [E.X_term,RingEquiv.apply_symm_apply,X,E.mul,map_one,mul_one]

private theorem shift_left (t : T) : ∃ s : T, E.X * t = s * E.X := by
  induction t using E.induction with
  | hz => exact ⟨0,by simp⟩
  | ha t v ht hv =>
    obtain ⟨a,ha⟩ := ht
    obtain ⟨b,hb⟩ := hv
    exact ⟨a+b,by rw [mul_add,ha,hb,add_mul]⟩
  | ht i a =>
    exact ⟨E.term i (σ a),by rw [E.X_term,X,E.mul,map_one,mul_one]⟩

variable (hp : ∀ x y : T, (∀ t : T, x * t * y ∈ J) → x ∈ J ∨ y ∈ J)
  (hx : E.X ∉ J)

include hp hx in
theorem cancel_X_right {a : T} (h : a * E.X ∈ J) : a ∈ J := by
  refine (hp a E.X ?_).resolve_right hx
  intro t
  obtain ⟨s,hs⟩ := E.shift_right t
  rw [mul_assoc,hs,← mul_assoc]
  exact J.mul_mem_right _ h

omit [J.IsTwoSided] in
include hp hx in
theorem cancel_X_left {a : T} (h : E.X * a ∈ J) : a ∈ J := by
  refine (hp E.X a ?_).resolve_left hx
  intro t
  obtain ⟨s,hs⟩ := E.shift_left t
  rw [hs,mul_assoc]
  exact J.mul_mem_left _ h

include hp hx in
theorem invariant_comap_of_prime : Invariant σ (J.comap E.C) := by
  intro a
  change E.C (σ a) ∈ J ↔ E.C a ∈ J
  constructor
  · intro h
    apply E.cancel_X_left J hp hx
    rw [E.XC]
    exact J.mul_mem_right _ h
  · intro h
    apply E.cancel_X_right J hp hx
    rw [← E.XC]
    exact J.mul_mem_left _ h

include hp hx in
theorem term_constant_of_prime {i : ℕ} {a : H} (h : E.term i a ∈ J) : E.C a ∈ J := by
  rw [E.term_eq] at h
  induction i with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ,← mul_assoc] at h
    exact ih (E.cancel_X_right J hp hx h)

variable (y : H) (hy : E.C y ∉ J) (u : k) (hu : u ≠ 0)
  (hu' : Function.Injective (fun n : ℕ => u ^ n))
  (hf : ∀ c : k, σ (algebraMap k H c) = algebraMap k H c)
  (he : σ y = algebraMap k H u * y)

local notation "φ" => algebraMap k H

include hf he in
private theorem eigen_pow (i : ℕ) : (σ^i) y = φ (u^i) * y := by
  induction i with
  | zero => rw [pow_zero,RingAut.one_apply,pow_zero,map_one,one_mul]
  | succ i ih =>
    rw [pow_succ',RingAut.mul_apply,ih,map_mul,hf,he,pow_succ,map_mul,mul_assoc]

include hu hf he in
private theorem eigen_normal (t : T) : ∃ s : T, E.C y * t = s * E.C y := by
  induction t using E.induction with
  | hz => exact ⟨0,by simp⟩
  | ha t v ht hv =>
    obtain ⟨a,ha⟩ := ht
    obtain ⟨b,hb⟩ := hv
    exact ⟨a+b,by rw [mul_add,ha,hb,add_mul]⟩
  | ht i a =>
    refine ⟨E.term i (a * φ ((u^i)⁻¹)),?_⟩
    rw [E.C_term]
    change E.term i _ = E.term i _ * E.term 0 y
    rw [E.mul,add_zero,eigen_pow y u hf he,← mul_assoc, mul_assoc a,← map_mul,
      inv_mul_cancel₀ (pow_ne_zero i hu),map_one,mul_one,mul_comm]

omit [J.IsTwoSided] in
include hp hy hu hf he in
private theorem cancel_eigen {a : T} (h : E.C y * a ∈ J) : a ∈ J := by
  refine (hp (E.C y) a ?_).resolve_left hy
  intro t
  obtain ⟨s,hs⟩ := E.eigen_normal y u hu hf he t
  rw [hs,mul_assoc]
  exact J.mul_mem_left _ h

include hf he in
private theorem spectral_step (a : H) (i r : ℕ) :
    E.term i a * E.C y - E.C (φ (u ^ r) * y) * E.term i a =
      E.C y * E.term i (φ (u ^ i - u ^ r) * a) := by
  rw [E.C_term,E.C_term]
  change E.term i a * E.term 0 y - _ = _
  rw [E.mul,add_zero,eigen_pow y u hf he,sub_eq_iff_eq_add,← E.term_add,map_sub]
  congr 1
  ring

include hp hx hy hu hu' hf he in
private theorem isolate_degree (s : Finset ℕ) (a : ℕ → H)
    (hs : ∑ i ∈ s, E.term i (a i) ∈ J) :
    ∀ i ∈ s, E.C (a i) ∈ J := by
  induction s using Finset.induction_on generalizing a with
  | empty => exact fun i hi => (Finset.notMem_empty i hi).elim
  | @insert r s hr ih =>
    let b (i : ℕ) := φ (u^i - u^r) * a i
    have h₁ := J.sub_mem (J.mul_mem_right (E.C y) hs)
      (J.mul_mem_left (E.C (φ (u ^ r) * y)) hs)
    rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib] at h₁
    have h₂ : E.C y * (∑ i ∈ insert r s, E.term i (b i)) ∈ J := by
      rw [Finset.mul_sum]
      simpa only [b,E.spectral_step y u hf he] using h₁
    have h₃ := E.cancel_eigen J hp y hy u hu hf he h₂
    have hb : b r = 0 := by simp [b]
    rw [Finset.sum_insert hr,hb,E.term_zero,zero_add] at h₃
    have h₄ (i : ℕ) (hi : i ∈ s) : E.C (a i) ∈ J := by
      have ne : u^i - u^r ≠ 0 := sub_ne_zero.mpr fun h => hr (hu' h ▸ hi)
      have hm := ih b h₃ i hi
      unfold b at hm
      rw [map_mul] at hm
      exact cancel_unit J (((isUnit_iff_ne_zero.mpr ne).map φ).map E.C) hm
    rw [Finset.sum_insert hr] at hs
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have hsum : ∑ j ∈ s, E.term j (a j) ∈ J := by
        apply J.sum_mem
        intro j hj
        rw [E.term_eq]
        exact J.mul_mem_right _ (h₄ j hj)
      exact E.term_constant_of_prime J hp hx ((J.add_mem_iff_left hsum).mp hs)
    · exact h₄ i hi

include hp hx hy hu hu' hf he in
theorem degree_separation {f : T} (h : f ∈ J) (i : ℕ) : E.C (E.coeff i f) ∈ J := by
  obtain ⟨n,hn⟩ := E.finite f
  by_cases hi : i ≤ n
  · have hsum : ∑ j ∈ Finset.range (n+1), E.term j (E.coeff j f) ∈ J := by
      rwa [E.expand (n := n) hn]
    exact E.isolate_degree J hp hx y hy u hu hu' hf he _ (fun j => E.coeff j f)
      hsum i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · rw [hn i (lt_of_not_ge hi),map_zero]
    exact J.zero_mem

omit [J.IsTwoSided] in
/-- Factoring by an ideal containing X leaves only the constant coefficient. -/
theorem sub_const_mem_of_X (hX : E.X ∈ J) (f : T) : f - E.C (E.coeff 0 f) ∈ J := by
  induction f using E.induction with
  | hz => simp
  | ha f g hf hg =>
    rw [map_add,map_add,add_sub_add_comm]
    exact J.add_mem hf hg
  | ht i a =>
    cases i with
    | zero =>
      rw [E.same]
      change E.C a - E.C a ∈ J
      rw [sub_self]
      exact J.zero_mem
    | succ i =>
      rw [E.other (Nat.zero_ne_add_one i),map_zero,sub_zero,E.term_eq,pow_succ,← mul_assoc]
      exact J.mul_mem_left _ hX

omit [J.IsTwoSided] in
theorem mem_iff_of_X (hX : E.X ∈ J) (f : T) :
    f ∈ J ↔ E.coeff 0 f ∈ J.comap E.C := by
  change f ∈ J ↔ E.C (E.coeff 0 f) ∈ J
  have h := E.sub_const_mem_of_X J hX f
  exact ⟨fun hf => (J.sub_mem_iff_right hf).mp h, fun hf => (J.sub_mem_iff_left hf).mp h⟩

include hp in
theorem prime_comap_of_X (hX : E.X ∈ J) (hne : J ≠ ⊤) : (J.comap E.C).IsPrime := by
  constructor
  · rw [Ideal.ne_top_iff_one]
    change E.C 1 ∉ J
    rw [map_one]
    exact J.ne_top_iff_one.mp hne
  · intro a b hm
    change E.C (a*b) ∈ J at hm
    apply hp (E.C a) (E.C b)
    intro t
    have hd := J.mul_mem_right (E.C b) (J.mul_mem_left (E.C a) (E.sub_const_mem_of_X J hX t))
    rw [mul_sub,sub_mul] at hd
    have hc : E.C a * E.C (E.coeff 0 t) * E.C b ∈ J := by
      rw [← map_mul,← map_mul,mul_comm a,mul_assoc,map_mul]
      exact J.mul_mem_left _ hm
    exact (J.sub_mem_iff_left hc).mp hd

include hp in
theorem prime_of_X (hX : E.X ∈ J) (hne : J ≠ ⊤) : J.IsPrime := by
  refine ⟨hne, ?_⟩
  intro a b h
  rw [E.mem_iff_of_X J hX,E.convolution] at h
  have hc : E.coeff 0 a * E.coeff 0 b ∈ J.comap E.C := by
    simpa [RingAut.one_apply] using h
  rw [E.mem_iff_of_X J hX,E.mem_iff_of_X J hX b]
  exact (E.prime_comap_of_X J hp hX hne).mem_or_mem hc

end RingResearch.Height.Poly
