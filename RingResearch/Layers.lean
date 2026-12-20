module

public import RingResearch.Grid
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section


/-!
# Staggered finite-dimensional layers, with deviation omega

The zeroth layer is a single least element.
-/

namespace RingResearch
open Set

namespace Grid

def weight {n : ℕ} (x : Grid n) : ℕ := ∑ i, x i

theorem weight_mono {n : ℕ} : Monotone (@weight n) :=
  fun _ _ h => Finset.sum_le_sum fun i _ => h i

theorem weight_strict {n : ℕ} : StrictMono (@weight n) := by
  intro x y h
  apply Finset.sum_lt_sum (fun i _ => h.le i)
  obtain ⟨i, hi⟩ := not_forall.mp (show ¬∀ i, y i ≤ x i from not_le_of_gt h)
  exact ⟨i, Finset.mem_univ _, lt_of_not_ge hi⟩

theorem weight_finite (n m : ℕ) : {x : Grid n | weight x ≤ m}.Finite := by
  let f : {x : Grid n // weight x ≤ m} → (Fin n → Fin (m+1)) :=
    fun x i => ⟨x.val i, Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := x.val) (s := Finset.univ)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans x.property)⟩
  exact Finite.of_injective f fun x y h =>
    Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

end Grid

structure Layers where
  level : ℕ
  point : Grid level

namespace Layers

def weight (x : Layers) : ℕ := x.level + Grid.weight x.point

def Rel (x y : Layers) : Prop :=
  x.weight < y.level ∨ ∃ h : x.level = y.level, (h ▸ x.point : Grid y.level) ≤ y.point

theorem level_weight (x : Layers) : x.level ≤ x.weight := Nat.le_add_right _ _

theorem rel_refl (x : Layers) : Rel x x := .inr ⟨rfl, le_rfl⟩

theorem weight_le {x y : Layers} (h : Rel x y) : x.weight ≤ y.weight := by
  rcases h with h | ⟨h, h'⟩
  · exact h.le.trans (level_weight _)
  · cases x with | mk n v =>
    cases y with | mk m w =>
    change n = m at h
    subst m
    exact Nat.add_le_add_left (Grid.weight_mono (show v ≤ w from h')) n

theorem rel_trans {x y z : Layers} (h : Rel x y) (h' : Rel y z) : Rel x z := by
  rcases h' with h' | ⟨e, h'⟩
  · exact .inl (lt_of_le_of_lt (weight_le h) h')
  rcases h with h | ⟨d,h⟩
  · exact .inl (h.trans_eq e)
  cases x with | mk n v =>
  cases y with | mk m w =>
  cases z with | mk l u =>
  change n = m at d
  change m = l at e
  subst l
  subst m
  exact .inr ⟨rfl, le_trans (show v ≤ w from h) (show w ≤ u from h')⟩

theorem rel_antisymm {x y : Layers} (h : Rel x y) (h' : Rel y x) : x = y := by
  rcases h with h | ⟨d,h⟩
  · exact (h.not_ge ((level_weight y).trans (weight_le h'))).elim
  rcases h' with h' | ⟨e,h'⟩
  · exact (h'.not_ge (d.le.trans (level_weight y))).elim
  cases x with | mk n v =>
  cases y with | mk m w =>
  change n = m at d
  subst m
  have hv : v = w := le_antisymm h h'
  rw [hv]

instance : PartialOrder Layers where
  le := Rel
  le_refl := rel_refl
  le_trans _ _ _ := rel_trans
  le_antisymm _ _ := rel_antisymm

def layer (n : ℕ) : Grid n ↪o Layers := by
  refine OrderEmbedding.ofMapLEIff (fun x => ⟨n, x⟩) ?_
  intro x y
  constructor
  · rintro (h | ⟨e,h⟩)
    · exact (h.not_ge (level_weight ⟨n,x⟩)).elim
    · exact h
  · exact fun h => .inr ⟨rfl, h⟩

instance : OrderBot Layers where
  bot := ⟨0, 0⟩
  bot_le := by
    rintro ⟨n,x⟩
    cases n with
    | zero => exact .inr ⟨rfl, le_of_eq (Subsingleton.elim _ _)⟩
    | succ n =>
      left
      change 0 + Grid.weight (0 : Grid 0) < n+1
      simp [Grid.weight]

instance : Infinite Layers := Infinite.of_injective (fun n => Layers.mk n 0)
  (fun _ _ h => congrArg level h)

theorem weight_strict : StrictMono weight := by
  intro x y h
  have hn := h.ne
  rcases h.le with h | ⟨e,h⟩
  · exact h.trans_le (level_weight y)
  cases x with | mk n v =>
  cases y with | mk m w =>
  change n = m at e
  subst m
  have hlt : v < w := lt_of_le_of_ne h (fun hv => hn (by rw [hv]))
  exact Nat.add_lt_add_left (Grid.weight_strict hlt) n

theorem weight_finite (m : ℕ) : {x : Layers | weight x ≤ m}.Finite := by
  apply Set.Finite.of_finite_fibers level
  · refine (finite_Iic m).subset ?_
    rintro _ ⟨x,hx,rfl⟩
    exact (level_weight x).trans hx
  · intro n _
    apply ((Grid.weight_finite n m).image (layer n)).subset
    rintro ⟨k,v⟩ ⟨h₁,h₂⟩
    change k = n at h₂
    subst k
    exact ⟨v, (Nat.le_add_left _ n).trans h₁, rfl⟩

theorem pwo_level (n : ℕ) : {x : Layers | x.level ≤ n}.IsPWO := by
  have hl (j : ℕ) : (layer j '' Set.univ).IsPWO :=
    (isPWO_univ_iff.mpr inferInstance).image_of_monotone (layer j).monotone
  induction n with
  | zero =>
    apply (hl 0).mono
    rintro ⟨k,x⟩ h
    have he : k = 0 := Nat.eq_zero_of_le_zero h
    subst k
    exact ⟨x,trivial,rfl⟩
  | succ n ih =>
    apply (ih.union (hl (n+1))).mono
    rintro ⟨k,x⟩ h
    rcases lt_or_eq_of_le (show k ≤ n+1 from h) with h' | rfl
    · exact .inl (Nat.le_of_lt_succ h')
    · exact .inr ⟨x,trivial,rfl⟩

instance : WellQuasiOrderedLE Layers where
  wqo := by
    intro f
    by_cases h : ∃ i, (f 0).weight < (f i).level
    · obtain ⟨i, hi⟩ := h
      exact ⟨0,i, Nat.pos_of_ne_zero (fun he => by rw [he] at hi; exact hi.not_ge (level_weight _)), .inl hi⟩
    · have hb (i : ℕ) : (f i).level ≤ (f 0).weight := le_of_not_gt fun h' => h ⟨i,h'⟩
      obtain ⟨g,hg⟩ := (pwo_level (f 0).weight).exists_monotone_subseq (f := f) hb
      exact ⟨g 0,g 1,g.strictMono (by decide : 0 < 1),hg (by decide : 0 ≤ 1)⟩

theorem acc : WellFoundedGT (Ups Layers) := Ups.acc

theorem dimension : ExactDev Ordinal.omega0 (Ups Layers) := by
  constructor
  · apply Ups.dev_of_nonempty
    rintro L U _ ⟨v, hv⟩
    let Z (i : Fin (v.weight+1)) := Grid i.val
    let f (i : Fin (v.weight+1)) : Z i → Layers := layer i.val
    have hf : ∀ i, Monotone (f i) := fun i => (layer i.val).monotone
    have hc : ∀ x ∈ U.val, x ∉ L.val → ∃ i y, f i y = x := by
      intro x _ hx
      have hle : x.level ≤ v.weight :=
        le_of_not_gt fun hgt => hx (L.property (show v ≤ x from .inl hgt) hv)
      exact ⟨⟨x.level, Nat.lt_succ_of_le hle⟩, x.point, rfl⟩
    refine .inr ⟨v.weight, Ordinal.natCast_lt_omega0 _, ?_⟩
    apply Dev.pull _ (Ups.restrictCover L U f hf hc)
    exact Dev.pi fun i => (Grid.dimension i.val).1.mono (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))
  · rintro (h | ⟨b, hb, hd⟩)
    · exact false_of_nontrivial_of_subsingleton (Ups Layers)
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hb
    apply (Grid.dimension (n+1)).2
    exact .inr ⟨n, Nat.cast_lt.mpr n.lt_succ_self, hd.pull (Ups.lift (layer _))⟩

end Layers
end RingResearch
