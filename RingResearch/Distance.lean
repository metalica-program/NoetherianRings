module

public import RingResearch.Layers

@[expose] public section


/-!
# Compatible numberings and the triangle inequality
-/

namespace RingResearch

open Set

structure Listing (X : Type) [PartialOrder X] where
  xi : ℕ ≃ X
  reflect : ∀ {i j}, xi i ≤ xi j → i ≤ j
  least : ∀ j, xi 0 ≤ xi j

namespace Listing

variable {X : Type} [PartialOrder X]

/-- Rank each point inside its finite weight sublevel, then separate the
weight sublevels by sums of their cardinalities. -/
theorem exists_monotone_code (w : X → ℕ) (hw : StrictMono w)
    (hf : ∀ m, {x | w x ≤ m}.Finite) :
    ∃ f : X → ℕ, Function.Injective f ∧ Monotone f := by
  classical
  let A (m : ℕ) := {x : X // w x ≤ m}
  let : ∀ m, Fintype (A m) := fun m => (hf m).fintype
  let s (m : ℕ) := ∑ i ∈ Finset.range m, Fintype.card (A i)
  have hs (m : ℕ) : s (m+1) = s m + Fintype.card (A m) :=
    Finset.sum_range_succ _ _
  have hm : Monotone s :=
    monotone_nat_of_le_succ fun m => by rw [hs]; exact Nat.le_add_right _ _
  let g (m : ℕ) (x : A m) := s m + (Fintype.equivFin (A m) x).val
  let f (x : X) := g (w x) ⟨x,le_rfl⟩
  have hlt {x y : X} (h : w x < w y) : f x < f y := by
    calc f x < s (w x + 1) := by
              rw [hs]
              exact Nat.add_lt_add_left (Fintype.equivFin (A (w x)) ⟨x,le_rfl⟩).isLt _
         _ ≤ s (w y) := hm h
         _ ≤ f y := Nat.le_add_right _ _
  refine ⟨f, ?_, (show StrictMono f from fun _ _ h => hlt (hw h)).monotone⟩
  intro x y he
  have heq : w x = w y := le_antisymm
    (le_of_not_gt fun h => (hlt h).ne he.symm)
    (le_of_not_gt fun h => (hlt h).ne he)
  have aux (m n : ℕ) (u : A m) (v : A n) (hmn : m = n)
      (h : g m u = g n v) : u.val = v.val := by
    subst n
    have hh := (Fintype.equivFin (A m)).injective (Fin.ext (Nat.add_left_cancel h))
    exact congrArg Subtype.val hh
  exact aux _ _ ⟨x,le_rfl⟩ ⟨y,le_rfl⟩ heq he

theorem exists_listing [OrderBot X] [Infinite X] (w : X → ℕ) (hw : StrictMono w)
    (hf : ∀ m, {x | w x ≤ m}.Finite) : Nonempty (Listing X) := by
  obtain ⟨f, hi, hm⟩ := exists_monotone_code w hw hf
  let : Infinite (range f) := (infinite_range_of_injective hi).to_subtype
  let e := Nat.Subtype.orderIsoOfNat (range f)
  let b := Equiv.ofInjective f hi
  let ξ : ℕ ≃ X := e.toEquiv.trans b.symm
  have hξ (n : ℕ) : f (ξ n) = (e n).val := congrArg Subtype.val (b.apply_symm_apply (e n))
  have hh {i j : ℕ} (h : ξ i ≤ ξ j) : i ≤ j := by
    apply e.le_iff_le.mp
    change (e i).val ≤ (e j).val
    rw [← hξ, ← hξ]
    exact hm h
  refine ⟨⟨ξ, hh, ?_⟩⟩
  obtain ⟨i,hi⟩ := ξ.surjective ⊥
  have he : i = 0 := Nat.eq_zero_of_le_zero (hh (hi.le.trans bot_le))
  subst i
  exact fun _ => hi.le.trans bot_le

theorem grid2 : Nonempty (Listing (Grid 2)) :=
  exists_listing Grid.weight Grid.weight_strict (Grid.weight_finite 2)

theorem layers : Nonempty (Listing Layers) :=
  exists_listing Layers.weight Layers.weight_strict Layers.weight_finite

open Classical in
noncomputable def err (p : Listing X) (i j : ℕ) := if p.xi i ≤ p.xi j then 0 else 1

noncomputable def d (p : Listing X) (i j : ℕ) :=
  if i < j then j-i + p.err i j else 0

variable (p : Listing X) {i j k : ℕ}

theorem err_le (i j : ℕ) : p.err i j ≤ 1 := by unfold err; split <;> decide

theorem err_zero : p.err i j = 0 ↔ p.xi i ≤ p.xi j := by
  classical
  simp [err]

theorem d_zero (h : j ≤ i) : p.d i j = 0 := ite_eq_right (not_lt_of_ge h)

@[simp] theorem d_self (i : ℕ) : p.d i i = 0 := p.d_zero le_rfl

@[simp] theorem d_to_zero (i : ℕ) : p.d i 0 = 0 := p.d_zero (Nat.zero_le _)

theorem d_le (h : i ≤ j) : p.d i j = j-i + p.err i j := by
  rcases h.eq_or_lt with rfl | h
  · rw [d_self, Nat.sub_self, p.err_zero.mpr le_rfl, Nat.zero_add]
  · exact ite_eq_left h

@[simp] theorem d_from_zero (j : ℕ) : p.d 0 j = j := by
  rw [p.d_le (Nat.zero_le _), p.err_zero.mpr (p.least j), Nat.sub_zero, Nat.add_zero]

theorem d_eq_zero : p.d i j = 0 ↔ j ≤ i := by
  refine ⟨fun h => le_of_not_gt fun h' => ?_, p.d_zero⟩
  rw [p.d_le h'.le] at h
  omega

theorem triangle (i j k : ℕ) : p.d i k ≤ p.d i j + p.d j k := by
  by_cases hik : k ≤ i
  · rw [p.d_zero hik]; exact Nat.zero_le _
  have hi := lt_of_not_ge hik
  rw [p.d_le hi.le]
  have hb := p.err_le i k
  by_cases hji : j < i
  · rw [p.d_zero hji.le, p.d_le (hji.trans hi).le]
    omega
  by_cases hkj : k < j
  · rw [p.d_zero hkj.le, p.d_le (hi.trans hkj).le]
    omega
  rw [p.d_le (le_of_not_gt hji), p.d_le (le_of_not_gt hkj)]
  by_cases h₁ : p.err i j = 0
  · by_cases h₂ : p.err j k = 0
    · have := p.err_zero.mpr ((p.err_zero.mp h₁).trans (p.err_zero.mp h₂))
      omega
    · omega
  · omega

def LeftEdge (a i j : ℕ) : Prop := p.d j i + p.d i a = p.d j a
def RightEdge (a i j : ℕ) : Prop := p.d a i + p.d i j = p.d a j

theorem left_zero : p.LeftEdge 0 i j ↔ i ≤ j := by simp [LeftEdge, d_eq_zero]

theorem right_zero : p.RightEdge 0 i j ↔ p.xi i ≤ p.xi j := by
  simp only [RightEdge, d_from_zero]
  constructor
  · intro h
    have hij : i ≤ j := by omega
    rw [p.d_le hij] at h
    exact p.err_zero.mp (by omega)
  · intro h
    have hij := p.reflect h
    rw [p.d_le hij, p.err_zero.mpr h]
    omega

theorem left_tail {a : ℕ} (ha : a ≤ i) (h : i ≤ j) : p.LeftEdge a i j := by
  rw [LeftEdge, p.d_zero h, p.d_zero ha, p.d_zero (ha.trans h), Nat.zero_add]

theorem right_color {a : ℕ} (ha : a ≤ i) (hc : p.err a i = p.err a j)
    (h : p.xi i ≤ p.xi j) : p.RightEdge a i j := by
  have hij := p.reflect h
  rw [RightEdge, p.d_le ha, p.d_le hij, p.d_le (ha.trans hij), p.err_zero.mpr h, hc]
  omega

end Listing
end RingResearch
