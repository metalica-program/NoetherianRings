module

public import RingResearch.NHSmall
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public section


/-!
# Completely prime extensions and contractions

Mathlib's Ideal.IsPrime here is the elementwise property. We require
Ideal.IsTwoSided separately.
-/

namespace RingResearch.Height

variable {H T k : Type} [CommRing H] [Ring T] [Field k] [Algebra k H] {σ : RingAut H}

def Invariant (σ : RingAut H) (J : Ideal H) : Prop := ∀ x, σ x ∈ J ↔ x ∈ J

theorem Invariant.pow {J : Ideal H} (h : Invariant σ J) (n : ℕ) (x : H) :
    (σ^n) x ∈ J ↔ x ∈ J := by
  induction n with
  | zero => rw [pow_zero,RingAut.one_apply]
  | succ n ih => rw [pow_succ',RingAut.mul_apply,h _,ih]

namespace Poly
variable (E : Poly σ T)

theorem term_coeff (n i : ℕ) (a : H) (y : T) :
    E.coeff n (E.term i a * y) =
      if i ≤ n then a * (σ^i) (E.coeff (n-i) y) else 0 := by
  induction y using E.induction with
  | hz => simp
  | ha u v hu hv =>
    rw [mul_add,map_add,hu,hv,map_add,map_add,mul_add]
    split <;> simp
  | ht j b =>
    rw [E.mul]
    by_cases hh : n = i+j
    · subst n
      rw [E.same,ite_eq_left (Nat.le_add_right _ _),Nat.add_sub_cancel_left,E.same]
    · rw [E.other hh]
      split
      · rw [E.other (show n-i ≠ j by omega),map_zero,mul_zero]
      · rfl

theorem convolution (n : ℕ) (x y : T) :
    E.coeff n (x*y) = ∑ i ∈ Finset.range (n+1), E.coeff i x * (σ^i) (E.coeff (n-i) y) := by
  induction x using E.induction with
  | hz => simp
  | ha u v hu hv =>
    simp only [add_mul,map_add,Finset.sum_add_distrib,hu,hv]
  | ht j b =>
    rw [E.term_coeff]
    by_cases hh : j ≤ n
    · rw [ite_eq_left hh,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega)),E.same]
      intro i _ ne
      rw [E.other ne,zero_mul]
    · rw [ite_eq_right hh]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      rw [E.other (show i ≠ j by have := Finset.mem_range.mp hi; omega),zero_mul]

def extIdeal (J : Ideal H) (h : Invariant σ J) : Ideal T where
  carrier := {x | ∀ i, E.coeff i x ∈ J}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro x y hx hy i
    rw [map_add]
    exact J.add_mem (hx i) (hy i)
  smul_mem' := by
    intro x y hy n
    change E.coeff n (x * y) ∈ J
    rw [E.convolution]
    exact J.sum_mem (fun i _ => J.mul_mem_left _ ((h.pow i _).mpr (hy _)))

instance ext_two (J : Ideal H) (h : Invariant σ J) : (E.extIdeal J h).IsTwoSided := by
  constructor
  intro x y hx n
  rw [E.convolution]
  exact J.sum_mem (fun i _ => J.mul_mem_right _ (hx i))

theorem const_mem (J : Ideal H) (h : Invariant σ J) (a : H) :
    E.C a ∈ E.extIdeal J h ↔ a ∈ J := by
  change (∀ i, E.coeff i (E.term 0 a) ∈ J) ↔ _
  constructor
  · intro he
    simpa only [E.same] using he 0
  · intro ha i
    rcases i with _ | i
    · rwa [E.same]
    · rw [E.other (Nat.succ_ne_zero i)]
      exact J.zero_mem

theorem ext_prime {J : Ideal H} (h : Invariant σ J) (pj : J.IsPrime) :
    (E.extIdeal J h).IsPrime := by
  classical
  constructor
  · rw [Ideal.ne_top_iff_one,← map_one E.C,E.const_mem]
    exact J.ne_top_iff_one.mp pj.ne_top
  · intro x y hxy
    by_contra! bad
    have first {z : T} (hz : z ∉ E.extIdeal J h) :
        ∃ i, E.coeff i z ∉ J ∧ ∀ l < i, E.coeff l z ∈ J := by
      have h' := not_forall.mp (show ¬ ∀ i, E.coeff i z ∈ J from hz)
      exact ⟨_,Nat.find_spec h',fun l hl => not_not.mp (Nat.find_min h' hl)⟩
    obtain ⟨i,hi,li⟩ := first bad.1
    obtain ⟨j,hj,lj⟩ := first bad.2
    let f (l : ℕ) := E.coeff l x * (σ^l) (E.coeff (i+j-l) y)
    let F := Finset.range (i+j+1)
    have hx : E.coeff (i+j) (x*y) ∈ J := hxy _
    rw [E.convolution,← Finset.add_sum_erase F f (a := i)
      (Finset.mem_range.mpr (by omega))] at hx
    have he : ∑ l ∈ F.erase i, f l ∈ J := by
      apply J.sum_mem
      intro l hl
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hl).1 with hli | hil
      · exact J.mul_mem_right _ (li l hli)
      · have hl' : l < i+j+1 := Finset.mem_range.mp (Finset.mem_erase.mp hl).2
        exact J.mul_mem_left _ ((h.pow l _).mpr (lj (i+j-l) (by omega)))
    have hd := (J.add_mem_iff_left he).mp hx
    unfold f at hd
    rw [Nat.add_sub_cancel_left] at hd
    exact (pj.mem_or_mem hd).elim hi (fun hb => hj ((h.pow i _).mp hb))

include E in
theorem domain [IsDomain H] : IsDomain T := by
  have hin : Invariant σ ⊥ := by intro x; simp
  have pb : (⊥ : Ideal H).IsPrime := by infer_instance
  have he : E.extIdeal ⊥ hin = ⊥ := by
    apply le_bot_iff.mp
    intro z hz
    apply (Ideal.mem_bot).mpr
    apply E.ext
    intro i
    rw [map_zero]
    exact Ideal.mem_bot.mp (hz i)
  have pp := E.ext_prime hin pb
  rw [he] at pp
  have : Nontrivial T := ⟨0,1,fun h => zero_ne_one (E.C_inj (by rw [map_zero,map_one,h]))⟩
  have : NoZeroDivisors T := ⟨fun h => by
    simpa only [Ideal.mem_bot] using pp.mem_or_mem (Ideal.mem_bot.mpr h)⟩
  exact NoZeroDivisors.to_isDomain _

end Poly
end RingResearch.Height
