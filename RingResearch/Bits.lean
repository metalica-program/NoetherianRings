module

public import RingResearch.Formula
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finsupp.Fintype
public import Mathlib.Data.Finsupp.Order

@[expose] public section


/-!
# The elementary abelian group and the carry in binary addition
-/

namespace RingResearch

abbrev Bits := ℕ →₀ ZMod 2
abbrev Exps := ℕ →₀ ℕ

namespace Bits

noncomputable section

def level (g : Bits) : ℕ := g.support.sup Nat.succ

@[simp] theorem base : level 0 = 0 := by simp [level]

theorem onto : Function.Surjective level := by
  intro n
  cases n with
  | zero => exact ⟨0,base⟩
  | succ m =>
    refine ⟨Finsupp.single m 1, ?_⟩
    rw [level,Finsupp.support_single _ one_ne_zero,Finset.sup_singleton]

theorem max_add (g h : Bits) : level (g+h) ≤ max (level g) (level h) := by
  apply Finset.sup_le
  intro i hi
  rcases Finset.mem_union.mp (Finsupp.support_add hi) with ha | hb
  · exact le_max_of_le_left (Finset.le_sup (f := Nat.succ) ha)
  · exact le_max_of_le_right (Finset.le_sup (f := Nat.succ) hb)

theorem finite (n : ℕ) : {g : Bits | level g ≤ n}.Finite := by
  let f : {g : Bits // level g ≤ n} → (Fin n → ZMod 2) := fun g i => g.val i.val
  have hz (g : {g : Bits // level g ≤ n}) (i : ℕ) (h : ¬i < n) : g.val i = 0 := by
    by_contra hh
    exact h ((Finset.le_sup (f := Nat.succ) (Finsupp.mem_support_iff.mpr hh)).trans g.property)
  apply Finite.of_injective f
  intro g h he
  apply Subtype.ext
  apply Finsupp.ext
  intro i
  by_cases hi : i < n
  · exact congrFun he ⟨i,hi⟩
  · rw [hz g _ hi,hz h _ hi]

def levels : Levels Bits := ⟨level,onto,base,finite,max_add⟩

instance : Binary Bits where
  twice g := by
    apply Finsupp.ext
    intro i
    apply ZMod.val_injective 2
    rw [Finsupp.add_apply, Finsupp.zero_apply, ZMod.val_add,ZMod.val_zero]
    omega
  closure s := by
    let n := s.sup level
    refine ⟨(finite n).toFinset,?_,?_,?_⟩
    · intro i hi
      exact (finite n).mem_toFinset.mpr (Finset.le_sup (f := level) hi)
    · exact (finite n).mem_toFinset.mpr (show level 0 ≤ n from base.le.trans (Nat.zero_le n))
    · intro g hg h hh
      exact (finite n).mem_toFinset.mpr ((max_add g h).trans
        (max_le ((finite n).mem_toFinset.mp hg) ((finite n).mem_toFinset.mp hh)))

def bit (g : Bits) : Exps := g.mapRange ZMod.val ZMod.val_zero

def carry (g h : Bits) : Exps := bit g ⊓ bit h

theorem bit_lt (g : Bits) (i : ℕ) : bit g i < 2 := ZMod.val_lt (g i)

theorem carry_id (g h : Bits) :
    bit g + bit h = bit (g+h) + (carry g h + carry g h) := by
  apply Finsupp.ext
  intro i
  simp only [carry, Finsupp.add_apply,Finsupp.inf_apply,bit,
    Finsupp.mapRange_apply,ZMod.val_add]
  have := ZMod.val_lt (g i)
  have := ZMod.val_lt (h i)
  omega

@[simp] theorem bit_zero : bit 0 = 0 := by
  ext i
  simp [bit]

@[simp] theorem carry_zero (g : Bits) : carry 0 g = 0 := by
  ext i
  simp [carry]

@[simp] theorem zero_carry (g : Bits) : carry g 0 = 0 := by
  ext i
  simp [carry]

theorem carry_assoc (g h k : Bits) :
    carry g h + carry (g+h) k = carry h k + carry g (h+k) := by
  apply Finsupp.ext
  intro i
  have H (x y : Bits) := DFunLike.congr_fun (carry_id x y) i
  have h₁ := H g h
  have h₂ := H (g+h) k
  have h₃ := H h k
  have h₄ := H g (h+k)
  simp only [Finsupp.add_apply,add_assoc] at h₁ h₂ h₃ h₄ ⊢
  omega

/-- Distinct group components cannot share the same shifted degree. -/
theorem degree_separates {g h : Bits} {u v : Exps}
    (he : u + u + bit g = v + v + bit h) : g = h := by
  apply Finsupp.ext
  intro i
  have hv := DFunLike.congr_fun he i
  have hg := bit_lt g i
  have hh := bit_lt h i
  simp only [Finsupp.add_apply] at hv
  apply ZMod.val_injective 2
  change bit g i = bit h i
  omega

end
end Bits
end RingResearch
