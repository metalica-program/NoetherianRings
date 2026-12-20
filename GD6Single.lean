module

public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finsupp.Fintype
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.Algebra.Category.ModuleCat.Ext.Baer

@[expose] public section


/-! # A two-sided Noetherian domain of right global dimension 2 and right Krull dimension 3

Main theorem: RingResearch.GD.counterexample (end of file).
Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
-/

/- Source: RingResearch/Deviation.lean -/
section
/-!
# Gabriel–Rentschler dimension via deviation

We need only small ordinals. In all applications the partially ordered sets
are small. On a submodule lattice the intervals in this definition are
exactly the submodule lattices of successive subquotients.
-/

namespace RingResearch

open Set Filter
abbrev Ord := Ordinal.{0}

variable {X Y Z : Type} [PartialOrder X] [PartialOrder Y] [PartialOrder Z]

/-- The deviation is at most `a`. We use the convention that a one-element
interval has deviation -1 and hence is small even at `a = 0`. -/
def Dev (a : Ord) (X : Type) [PartialOrder X] : Prop :=
  ∀ f : ℕ → X, Antitone f →
    ∀ᶠ i in atTop, Subsingleton (Icc (f (i+1)) (f i)) ∨
      ∃ b : Iio a, Dev b.val (Icc (f (i+1)) (f i))
termination_by a
decreasing_by exact b.property

def Below (a : Ord) (X : Type) [PartialOrder X] : Prop :=
  Subsingleton X ∨ ∃ b : Ord, b < a ∧ Dev b X

def ExactDev (a : Ord) (X : Type) [PartialOrder X] : Prop :=
  Dev a X ∧ ¬ Below a X

variable {a b : Ord}

theorem dev_iff : Dev a X ↔
    ∀ f : ℕ → X, Antitone f → ∀ᶠ i in atTop, Below a (Icc (f (i+1)) (f i)) := by
  rw [Dev]
  simp only [Below, Subtype.exists, mem_Iio, exists_prop]

theorem Below.mono (h : Below a X) (ab : a ≤ b) : Below b X := by
  rcases h with h | ⟨c, ca, h⟩
  · exact .inl h
  · exact .inr ⟨c, ca.trans_le ab, h⟩

theorem Dev.mono (h : Dev a X) (ab : a ≤ b) : Dev b X :=
  dev_iff.mpr fun f hf => (dev_iff.mp h f hf).mono fun _ hi => hi.mono ab

def iccMap (e : X ↪o Y) (x y : X) : Icc x y ↪o Icc (e x) (e y) :=
  OrderEmbedding.ofMapLEIff
    (fun z => ⟨e z, e.monotone z.property.1, e.monotone z.property.2⟩)
    (fun _ _ => e.le_iff_le)

theorem Dev.pull {X Y : Type} [PartialOrder X] [PartialOrder Y] {a : Ord} (h : Dev a Y) (e : X ↪o Y) : Dev a X := by
  rw [dev_iff] at h ⊢
  intro f hf
  apply (h (e ∘ f) (e.monotone.comp_antitone hf)).mono
  intro i hi
  let iMap := iccMap e (f (i+1)) (f i)
  rcases hi with hs | ⟨c, ca, hc⟩
  · exact .inl ⟨fun x y => iMap.injective (hs.elim _ _)⟩
  · exact .inr ⟨c, ca, hc.pull iMap⟩
termination_by a

theorem Below.pull (h : Below a Y) (e : X ↪o Y) : Below a X := by
  rcases h with h | ⟨c, ca, h⟩
  · exact .inl ⟨fun x y => e.injective (h.elim _ _)⟩
  · exact .inr ⟨c, ca, h.pull e⟩

theorem below_subsingleton (a : Ord) (X : Type) [PartialOrder X] [Subsingleton X] :
    Below a X := .inl inferInstance

theorem below_icc_self (x : X) : Below a (Icc x x) :=
  Or.inl ⟨fun u v => Subtype.ext <|
    (le_antisymm u.property.2 u.property.1).trans
      (le_antisymm v.property.2 v.property.1).symm⟩

theorem dev_subsingleton (a : Ord) (X : Type) [PartialOrder X] [Subsingleton X] :
    Dev a X := by
  apply dev_iff.mpr
  intro f _
  exact Eventually.of_forall fun i => by rw [Subsingleton.elim (f (i+1)) (f i)]; exact below_icc_self _

theorem Below.toDev (h : Below a X) : Dev a X := by
  rcases h with h | ⟨c, ca, h⟩
  · exact dev_subsingleton _ _
  · exact h.mono ca.le

def iccProd (x y : X × Y) :
    Icc x y ↪o Icc x.1 y.1 × Icc x.2 y.2 :=
  OrderEmbedding.ofMapLEIff
    (fun z => (⟨z.val.1, z.property.1.1, z.property.2.1⟩,
      ⟨z.val.2, z.property.1.2, z.property.2.2⟩))
    (fun _ _ => Iff.rfl)

theorem Dev.prod {X Y : Type} [PartialOrder X] [PartialOrder Y] {a : Ord} (hx : Dev a X) (hy : Dev a Y) : Dev a (X × Y) := by
  apply dev_iff.mpr
  intro f hf
  have hl := dev_iff.mp hx (fun n => (f n).1) (fun _ _ le => (hf le).1)
  have hr := dev_iff.mp hy (fun n => (f n).2) (fun _ _ le => (hf le).2)
  apply (hl.and hr).mono
  intro i hi
  apply Below.pull _ (iccProd _ _)
  rcases hi with ⟨h₁ | ⟨b, ba, h₁⟩, h₂ | ⟨c, ca, h₂⟩⟩
  · exact .inl inferInstance
  · exact .inr ⟨c, ca, (dev_subsingleton c _).prod h₂⟩
  · exact .inr ⟨b, ba, h₁.prod (dev_subsingleton b _)⟩
  · exact .inr ⟨max b c, max_lt ba ca, (h₁.mono (le_max_left _ _)).prod (h₂.mono (le_max_right _ _))⟩
termination_by a
decreasing_by all_goals first | assumption | exact max_lt ba ca

theorem Below.prod (hx : Below a X) (hy : Below a Y) : Below a (X × Y) := by
  rcases hx with h₁ | ⟨b, ba, h₁⟩ <;> rcases hy with h₂ | ⟨c, ca, h₂⟩
  · exact .inl inferInstance
  · exact .inr ⟨c, ca, (dev_subsingleton c _).prod h₂⟩
  · exact .inr ⟨b, ba, h₁.prod (dev_subsingleton b _)⟩
  · exact .inr ⟨max b c, max_lt ba ca, (h₁.mono (le_max_left _ _)).prod (h₂.mono (le_max_right _ _))⟩

end RingResearch
end


/- Source: RingResearch/UpperSets.lean -/
section
/-!
# Intervals and upper sets
-/

namespace RingResearch

open Set Filter Order
variable {X Y : Type} [PartialOrder X] [PartialOrder Y] {a : Ord}

theorem below_succ_iff : Below (succ a) X ↔ Dev a X := by
  constructor
  · rintro (h | ⟨b, hb, h⟩)
    · exact dev_subsingleton _ _
    · exact h.mono (lt_succ_iff.mp hb)
  · exact fun h => .inr ⟨a, lt_succ _, h⟩

theorem dev_of_wf [WellFoundedLT X] (a : Ord) : Dev a X := by
  apply dev_iff.mpr
  intro f hf
  obtain ⟨n, hn⟩ := WellFoundedLT.antitone_chain_condition hf
  exact (eventually_ge_atTop n).mono fun i hi => by
    rw [← hn i hi, ← hn (i+1) (hi.trans i.le_succ)]
    exact below_icc_self _

theorem not_dev_of_chain (f : ℕ → X) (hf : Antitone f) (h : ExactDev a Y)
    (e : ∀ n, Y ↪o Icc (f (n+1)) (f n)) : ¬Dev a X := by
  intro hd
  obtain ⟨n, hn⟩ := (dev_iff.mp hd f hf).exists
  exact h.2 (hn.pull (e n))

theorem dev_of_nz_intervals (bot : X) (hb : ∀ x : X, bot ≤ x)
    (hu : ∀ l u : X, l ≤ u → l ≠ bot → Below a (Icc l u)) : Dev a X := by
  apply dev_iff.mpr
  intro f hf
  by_cases h : ∃ n, f n = bot
  · obtain ⟨n, hn⟩ := h
    have heq : ∀ i, n ≤ i → f i = bot :=
      fun i hi => le_antisymm ((hf hi).trans_eq hn) (hb _)
    exact (eventually_ge_atTop n).mono fun i hi => by
      rw [heq i hi, heq (i+1) (hi.trans i.le_succ)]
      exact below_icc_self _
  · exact Eventually.of_forall (fun i => hu _ _ (hf i.le_succ) fun hi => h ⟨_, hi⟩)

theorem Dev.pi {ι : Type} [Finite ι] {Y : ι → Type} [∀ i, PartialOrder (Y i)]
    (h : ∀ i, Dev a (Y i)) : Dev a (∀ i, Y i) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    apply Dev.pull (ih (Y := fun j => Y (e j)) (fun j => h (e j)))
    exact OrderEmbedding.ofMapLEIff (fun f j => f (e j))
      (fun _ _ => ⟨fun h i => by obtain ⟨j, rfl⟩ := e.surjective i; exact h j,
        fun h j => h (e j)⟩)
  | h_empty => exact dev_subsingleton _ _
  | h_option ih =>
    apply Dev.pull ((h none).prod (ih (Y := fun j => Y (some j)) fun j => h (some j)))
    exact OrderEmbedding.ofMapLEIff (fun f => (f none, fun j => f (some j)))
      (fun _ _ => ⟨fun hh i => by cases i with
                    | none => exact hh.1
                    | some j => exact hh.2 j,
        fun hh => ⟨hh none, fun j => hh (some j)⟩⟩)

/-- Upper sets ordered by inclusion. The library's `UpperSet` uses reverse inclusion. -/
abbrev Ups (X : Type) [Preorder X] := {U : Set X // IsUpperSet U}

namespace Ups

def empty (X : Type) [PartialOrder X] : Ups X := ⟨∅, fun _ _ _ h => h.elim⟩
def full (X : Type) [PartialOrder X] : Ups X := ⟨univ, fun _ _ _ _ => trivial⟩

theorem nonempty_of_ne {U : Ups X} (h : U ≠ empty X) : U.val.Nonempty := by
  by_contra h'
  exact h (Subtype.ext (Set.not_nonempty_iff_eq_empty.mp h'))

instance instNontrivial [Nonempty X] : Nontrivial (Ups X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨empty X, full X, fun h => by
    have hx : x ∈ (empty X).val := (show full X = empty X from h.symm) ▸ (mem_univ x)
    exact hx.elim⟩

theorem acc [WellQuasiOrderedLE X] : WellFoundedGT (Ups X) := by
  rw [WellFoundedGT, RelEmbedding.wellFounded_iff_isEmpty]
  constructor
  intro a
  have hmono : StrictMono a := fun _ _ h => (a.map_rel_iff).2 h
  have hstep (n : ℕ) : ∃ x, x ∈ (a (n+1)).val ∧ x ∉ (a n).val := by
    exact Set.not_subset.mp (not_le_of_gt (hmono n.lt_succ_self))
  choose f hf using hstep
  obtain ⟨i, j, hij, hle⟩ := WellQuasiOrderedLE.wqo f
  exact (hf j).2 ((a j).property hle (hmono.monotone hij (hf i).1))

def pre (f : X → Y) (hf : Monotone f) (U : Ups Y) : Ups X :=
  ⟨f ⁻¹' U.val, fun _ _ h h' => U.property (hf h) h'⟩

/-- If the difference is covered by finitely many monotone images then its
interval embeds in the product of the upper-set lattices of the sources. -/
def restrictCover {ι : Type} {Z : ι → Type} [∀ i, PartialOrder (Z i)]
    (L U : Ups X) (f : ∀ i, Z i → X) (hf : ∀ i, Monotone (f i))
    (hc : ∀ x ∈ U.val, x ∉ L.val → ∃ i y, f i y = x) :
    Icc L U ↪o ∀ i, Ups (Z i) := by
  refine OrderEmbedding.ofMapLEIff (fun W i => pre (f i) (hf i) W.val) ?_
  intro W W'
  constructor
  · intro h x hx
    by_cases hl : x ∈ L.val
    · exact W'.property.1 hl
    · obtain ⟨i, y, rfl⟩ := hc x (W.property.2 hx) hl
      exact h i (show y ∈ (pre (f i) (hf i) W.val).val from hx)
  · exact fun h _ _ hx => h hx

def iccLift (e : Y ↪o X) (L U : Ups X) (hl : L ≤ U)
    (he : ∀ y, e y ∈ U.val ∧ e y ∉ L.val) :
    Ups Y ↪o Icc L U := by
  let g (W : Ups Y) : Ups X :=
    ⟨{x | x ∈ L.val ∨ ∃ y ∈ W.val, e y ≤ x}, by
      intro x x' h hx
      rcases hx with hL | ⟨y, hW, hy⟩
      · exact .inl (L.property h hL)
      · exact .inr ⟨y, hW, hy.trans h⟩⟩
  have hg (W : Ups Y) : g W ∈ Icc L U := by
    refine ⟨fun _ h => .inl h, ?_⟩
    rintro x (hL | ⟨y, _, hy⟩)
    · exact hl hL
    · exact U.property hy (he y).1
  refine OrderEmbedding.ofMapLEIff (fun W => ⟨g W, hg W⟩) ?_
  intro W W'
  change g W ≤ g W' ↔ W ≤ W'
  constructor
  · intro h y hy
    have he' : e y ∈ (g W').val := h (show e y ∈ (g W).val from .inr ⟨y, hy, le_rfl⟩)
    rcases he' with hL | ⟨z, hz, hzy⟩
    · exact ((he y).2 hL).elim
    · exact W'.property (e.le_iff_le.mp hzy) hz
  · rintro h x (hL | ⟨y, hy, he'⟩)
    · exact .inl hL
    · exact .inr ⟨y, h hy, he'⟩

def lift (e : Y ↪o X) : Ups Y ↪o Ups X :=
  (iccLift e (empty X) (full X) (fun _ _ => trivial)
    (fun _ => ⟨trivial, fun h => h.elim⟩)).trans
    (OrderEmbedding.ofMapLEIff (fun u => u.val) (fun _ _ => Iff.rfl))

theorem dev_of_nonempty (hu : ∀ L U : Ups X, L ≤ U → L.val.Nonempty → Below a (Icc L U)) :
    Dev a (Ups X) :=
  dev_of_nz_intervals (empty X) (fun _ _ h => h.elim)
    (fun L U h h' => hu L U h (nonempty_of_ne h'))

end Ups
end RingResearch
end


/- Source: RingResearch/Grid.lean -/
section
/-!
# Upper sets in finite powers of the natural numbers
-/

namespace RingResearch
open Set Order

abbrev Grid (n : ℕ) := Fin n → ℕ

namespace Grid

variable {n : ℕ}

def slice (i : Fin (n+1)) (k : ℕ) : Grid n ↪o Grid (n+1) := by
  refine OrderEmbedding.ofMapLEIff
    (fun x => Fin.insertNth (α := fun _ => ℕ) i k x) ?_
  intro x y
  constructor
  · intro h j
    simpa only [Fin.insertNth_apply_succAbove] using h (i.succAbove j)
  · intro h j
    rcases i.eq_self_or_eq_succAbove j with rfl | ⟨l, rfl⟩
    · simp only [Fin.insertNth_apply_same, le_refl]
    · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      exact h l

theorem slice_eq (i : Fin (n+1)) (x : Grid (n+1)) :
    slice i (x i) (fun j => x (i.succAbove j)) = x := by
  change i.insertNth (α := fun _ => ℕ) (x i) (fun j => x (i.succAbove j)) = x
  funext j
  rcases i.eq_self_or_eq_succAbove j with rfl | ⟨l, rfl⟩
  · exact Fin.insertNth_apply_same _ _ _
  · exact Fin.insertNth_apply_succAbove _ _ _ _

def tail (n m : ℕ) : Ups (Grid (n+1)) :=
  ⟨{x | m ≤ x 0}, fun _ _ h hm => le_trans hm (h 0)⟩

theorem antitone_tail (n : ℕ) : Antitone (tail n) :=
  fun _ _ h _ hx => le_trans h hx

def tailLayer (n m : ℕ) : Ups (Grid n) ↪o Icc (tail n (m+1)) (tail n m) := by
  refine Ups.iccLift (slice 0 m) _ _ (antitone_tail n m.le_succ) ?_
  intro x
  change m ≤ (Fin.insertNth (α := fun _ => ℕ) 0 m x) 0 ∧
    ¬ m+1 ≤ (Fin.insertNth (α := fun _ => ℕ) 0 m x) 0
  rw [Fin.insertNth_apply_same]
  exact ⟨le_rfl, Nat.not_succ_le_self _⟩

theorem step (h : Dev (n : Ord) (Ups (Grid n))) :
    Dev (↑n.succ) (Ups (Grid n.succ)) := by
  rw [Nat.cast_succ, ← Order.succ_eq_add_one]
  apply Ups.dev_of_nonempty
  rintro L U _ ⟨v, hv⟩
  rw [below_succ_iff]
  let F := Σ i : Fin (n+1), Fin (v i)
  let f (c : F) := (slice c.1 c.2.val : Grid n → Grid (n+1))
  have hf : ∀ c, Monotone (f c) := fun c => (slice c.1 c.2.val).monotone
  have hc : ∀ x ∈ U.val, x ∉ L.val → ∃ c y, f c y = x := by
    intro x _ hx
    have hnot : ¬ ∀ i, v i ≤ x i := fun h' => hx (L.property (show v ≤ x from h') hv)
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    exact ⟨⟨i, x i, lt_of_not_ge hi⟩, _, slice_eq i x⟩
  exact (Dev.pi (ι := F) (Y := fun _ => Ups (Grid n)) fun _ => h).pull
    (Ups.restrictCover L U f hf hc)

theorem dimension (n : ℕ) : ExactDev n (Ups (Grid n)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    constructor
    · exact dev_of_wf _
    · rintro (h | ⟨b, hb, _⟩)
      · exact false_of_nontrivial_of_subsingleton (Ups (Grid 0))
      · exact not_lt_zero hb
  | succ n ih =>
    refine ⟨step ih.1, ?_⟩
    rw [Nat.cast_succ, ← Order.succ_eq_add_one, below_succ_iff]
    exact not_dev_of_chain (tail n) (antitone_tail n) ih (tailLayer n)

theorem acc (n : ℕ) : WellFoundedGT (Ups (Grid n)) := Ups.acc

end Grid
end RingResearch
end


/- Source: RingResearch/Transitions.lean -/
section
/-!
# Orders of level sets closed under the two transition laws

The left and right laws are deliberately kept separate.
-/

namespace RingResearch
open Set

variable {X Y : Type} [PartialOrder X] [PartialOrder Y] {a : Ord}

theorem ExactDev.transfer (h : ExactDev a X) (e : Y ↪o X) (f : X ↪o Y) :
    ExactDev a Y := ⟨h.1.pull e, fun h' => h.2 (h'.pull f)⟩

theorem ExactDev.iso (h : ExactDev a X) (e : X ≃o Y) : ExactDev a Y :=
  h.transfer e.symm.toOrderEmbedding e.toOrderEmbedding

abbrev Closed (r : ℕ → ℕ → Prop) :=
  {S : Set ℕ // ∀ i j, i ∈ S → r i j → j ∈ S}

namespace Closed

variable {r : ℕ → ℕ → Prop}

/-- A finite initial segment followed by two colour classes. On each colour
the required edges include the order inherited from X. -/
def splitMap (e : ℕ ≃ X) (a : ℕ) (c : ℕ → ℕ) (hc : ∀ i, c i ≤ 1)
    (hr : ∀ i j, a ≤ i → c i = c j → e i ≤ e j → r i j) :
    Closed r ↪o Set (Fin a) × Ups X × Ups X := by
  let piece (t : ℕ) (S : Closed r) : Ups X :=
    ⟨{x | ∃ i, i ∈ S.val ∧ a ≤ i ∧ c i = t ∧ e i ≤ x}, by
      rintro x y h ⟨i,hi,ha,ht,hx⟩
      exact ⟨i,hi,ha,ht,hx.trans h⟩⟩
  let init (S : Closed r) : Set (Fin a) := {i | i.val ∈ S.val}
  refine OrderEmbedding.ofMapLEIff (fun S => (init S, piece 0 S, piece 1 S)) ?_
  intro S T
  constructor
  · intro h i hi
    by_cases ha : i < a
    · exact h.1 (show (⟨i,ha⟩ : Fin a) ∈ init S from hi)
    have hm : piece (c i) S ≤ piece (c i) T := by
      rcases (show c i = 0 ∨ c i = 1 from by have := hc i; omega) with he | he
      · rw [he]; exact h.2.1
      · rw [he]; exact h.2.2
    have hx : e i ∈ (piece (c i) T).val :=
      hm (show e i ∈ (piece (c i) S).val from ⟨i,hi,le_of_not_gt ha,rfl,le_rfl⟩)
    obtain ⟨j,hj,ha',he,hji⟩ := hx
    exact T.property j i hj (hr j i ha' he hji)
  · intro h
    have hm (t : ℕ) : piece t S ≤ piece t T := by
      rintro _ ⟨i,hi,ha,ht,hx⟩
      exact ⟨i,h hi,ha,ht,hx⟩
    exact ⟨fun _ hi => h hi, hm 0, hm 1⟩

def toUps (e : ℕ ≃ X) (hr : ∀ i j, r i j ↔ e i ≤ e j) : Closed r ↪o Ups X := by
  let f (S : Closed r) : Ups X := ⟨e '' S.val, by
    rintro x y h ⟨i,hi,rfl⟩
    obtain ⟨j,rfl⟩ := e.surjective y
    exact ⟨j,S.property i j hi ((hr i j).mpr h),rfl⟩⟩
  refine OrderEmbedding.ofMapLEIff f ?_
  intro S T
  constructor
  · intro h i hi
    obtain ⟨j,hj,he⟩ := h (show e i ∈ (f S).val from ⟨i,hi,rfl⟩)
    exact (e.injective he) ▸ hj
  · exact fun h => Set.image_mono h

def ofUps (e : ℕ ≃ X) (hr : ∀ i j, r i j ↔ e i ≤ e j) : Ups X ↪o Closed r := by
  let g (U : Ups X) : Closed r :=
    ⟨e ⁻¹' U.val, fun i j hi h => U.property ((hr i j).mp h) hi⟩
  refine OrderEmbedding.ofMapLEIff g ?_
  intro U V
  constructor
  · intro h x hx
    obtain ⟨i,rfl⟩ := e.surjective x
    exact h (show i ∈ (g U).val from hx)
  · exact fun h _ hi => h hi

end Closed

def gridOne : ℕ ≃o Grid 1 where
  toFun n _ := n
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := funext fun i => by rw [Fin.eq_zero i]
  map_rel_iff' := ⟨fun h => h 0, fun h _ => h⟩

theorem ups_nat : ExactDev 1 (Ups ℕ) := by
  have h := Grid.dimension 1
  rw [Nat.cast_one] at h
  exact h.transfer (Ups.lift gridOne.toOrderEmbedding) (Ups.lift gridOne.symm.toOrderEmbedding)

end RingResearch
end


/- Source: RingResearch/Cyclic.lean -/
section
/-!
# From cyclic quotients to the regular module

Everything is expressed directly in the lattice of left ideals. For the
right side we apply the same lemmas to the opposite ring.
-/

namespace RingResearch
open Set Filter Order

variable {X Y : Type} [PartialOrder X] [PartialOrder Y] {a : Ord}

theorem Dev.pullStrict {X Y : Type} [PartialOrder X] [PartialOrder Y]
    {a : Ord} {g : X → Y} (h : Dev a Y) (hg : StrictMono g) : Dev a X := by
  apply dev_iff.mpr
  intro f hf
  apply (dev_iff.mp h (g ∘ f) (hg.monotone.comp_antitone hf)).mono
  intro i hi
  have hle := hf i.le_succ
  let g' : Icc (f (i+1)) (f i) → Icc (g (f (i+1))) (g (f i)) :=
    fun x => ⟨g x.val,hg.monotone x.property.1,hg.monotone x.property.2⟩
  have hm : StrictMono g' := fun _ _ hh => hg hh
  rcases hi with hs | ⟨b,hb,hd⟩
  · have he : f (i+1) = f i := by
      by_contra hne
      have hl := hm (show (⟨f (i+1),le_rfl,hle⟩ : Icc (f (i+1)) (f i)) <
        ⟨f i,hle,le_rfl⟩ from show f (i+1) < f i from lt_of_le_of_ne hle hne)
      exact hl.ne (hs.elim _ _)
    rw [he]
    exact below_icc_self _
  · exact .inr ⟨b,hb,hd.pullStrict hm⟩
termination_by a

def Bound (a : Ord) (X : Type) [PartialOrder X] : Prop := WellFoundedGT X ∧ Dev a X

theorem Bound.pull (h : Bound a Y) (e : X ↪o Y) : Bound a X := by
  have := h.1
  exact ⟨e.wellFoundedGT,h.2.pull e⟩

theorem Bound.pullStrict {g : X → Y} (h : Bound a Y) (hg : StrictMono g) : Bound a X := by
  have := h.1
  exact ⟨hg.wellFoundedGT,h.2.pullStrict hg⟩

theorem Bound.prod (hx : Bound a X) (hy : Bound a Y) : Bound a (X × Y) := by
  have := hx.1
  have := hy.1
  exact ⟨inferInstance,hx.2.prod hy.2⟩

variable {A : Type} [Ring A]

/-- Submodule lattice of the left quotient by the left ideal generated by x. -/
abbrev Above (x : A) := {I : Ideal A // x ∈ I}

namespace Above

def split (x y : A) (I : Above (x*y)) : Above x × Above y :=
  (⟨Submodule.comap (LinearMap.mulRight A y) I.val,I.property⟩,
   ⟨I.val ⊔ Ideal.span {y},(show Ideal.span {y} ≤ I.val ⊔ Ideal.span {y} from le_sup_right)
     (Ideal.mem_span_singleton_self y)⟩)

theorem split_strict (x y : A) : StrictMono (split x y) := by
  intro I J h
  refine lt_of_le_not_ge ⟨Submodule.comap_mono h.le, sup_le_sup_right (show I.val ≤ J.val from h.le) (Ideal.span {y})⟩ ?_
  intro h'
  apply h.not_ge
  intro z hz
  have hz' : z ∈ I.val ⊔ Ideal.span {y} :=
    h'.2 (show z ∈ J.val ⊔ Ideal.span {y} from
      (show J.val ≤ J.val ⊔ Ideal.span {y} from le_sup_left) hz)
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hz'
  obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton'.mp hv
  have hj : w*y ∈ J.val := by
    rw [← add_sub_cancel_left u (w*y), he]
    exact J.val.sub_mem hz (h.le hu)
  have hi : w*y ∈ I.val :=
    h'.1 (show w ∈ Submodule.comap (LinearMap.mulRight A y) J.val from hj)
  exact he ▸ I.val.add_mem hu hi

theorem mul {x y : A} (hx : Bound a (Above x)) (hy : Bound a (Above y)) :
    Bound a (Above (x*y)) := (hx.prod hy).pullStrict (split_strict x y)

theorem one (a : Ord) (A : Type) [Ring A] : Bound a (Above (1 : A)) := by
  have ht (I : Above (1 : A)) : I.val = ⊤ := by
    apply top_unique
    intro x _
    simpa only [mul_one] using I.val.mul_mem_left x I.property
  have : Subsingleton (Above (1 : A)) :=
    ⟨fun I J => Subtype.ext ((ht I).trans (ht J).symm)⟩
  exact ⟨inferInstance, dev_subsingleton _ _⟩

theorem list {ι : Type} {p : ι → A} (h : ∀ i, Bound a (Above (p i))) (l : List ι) :
    Bound a (Above (l.map p).prod) := by
  induction l with
  | nil => exact one _ _
  | cons i l ih => exact mul (h i) ih

theorem upper (h : ∀ I : Ideal A, I ≠ ⊥ → ∃ x ∈ I, Bound a (Above x)) :
    IsNoetherianRing A ∧ Dev (succ a) (Ideal A) := by
  constructor
  · rw [isNoetherianRing_iff, isNoetherian_iff, wellFoundedGT_iff_monotone_chain_condition]
    intro f
    by_cases h₀ : ∀ n, f n = ⊥
    · exact ⟨0, fun n _ => (h₀ 0).trans (h₀ n).symm⟩
    obtain ⟨n,hn⟩ := not_forall.mp h₀
    obtain ⟨x,hx,hw,_⟩ := h (f n) hn
    let g : ℕ →o Above x :=
      ⟨fun i => ⟨f (n+i), f.monotone (Nat.le_add_right n i) hx⟩,
       fun _ _ hi => f.monotone (Nat.add_le_add_left hi _)⟩
    obtain ⟨m,hm⟩ := WellFoundedGT.monotone_chain_condition g
    refine ⟨n+m, ?_⟩
    intro i hi
    have he : f (n+m) = f (n+(i-n)) :=
      congrArg Subtype.val (hm (i-n) (by omega))
    rwa [Nat.add_sub_of_le (by omega : n ≤ i)] at he
  · apply dev_of_nz_intervals ⊥ (fun _ => bot_le)
    intro I J _ hn
    obtain ⟨x,hx,_,hd⟩ := h I hn
    rw [below_succ_iff]
    exact hd.pull (OrderEmbedding.ofMapLEIff
      (fun Z : Icc I J => (⟨Z.val,Z.property.1 hx⟩ : Above x)) (fun _ _ => Iff.rfl))

variable [IsDomain A]

def powers (c : A) (n : ℕ) : Ideal A := Ideal.span {c^n}

omit [IsDomain A] in
theorem powers_anti (c : A) : Antitone (powers c) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [powers, powers, Ideal.span_singleton_le_iff_mem, pow_succ']
  exact Ideal.mul_mem_left _ c (Ideal.mem_span_singleton_self _)

def layer (c : A) (hc : c ≠ 0) (n : ℕ) :
    Above c ↪o Icc (powers c (n+1)) (powers c n) := by
  let f := LinearMap.mulRight A (c^n)
  have hi : Function.Injective f := mul_left_injective₀ (pow_ne_zero _ hc)
  have hmem (I : Above c) :
      Submodule.map f I.val ∈ Icc (powers c (n+1)) (powers c n) := by
    constructor
    · rw [powers, Ideal.span_singleton_le_iff_mem]
      exact Submodule.mem_map.mpr ⟨c, I.property, (pow_succ' c n).symm⟩
    · intro x hx
      obtain ⟨w,_,rfl⟩ := Submodule.mem_map.mp hx
      exact Ideal.mem_span_singleton'.mpr ⟨w,rfl⟩
  exact OrderEmbedding.ofMapLEIff
    (fun I => ⟨Submodule.map f I.val,hmem I⟩)
    (fun I J => Submodule.map_le_map_iff_of_injective hi I.val J.val)

theorem conclude (h : ∀ I : Ideal A, I ≠ ⊥ → ∃ x ∈ I, Bound a (Above x))
    {c : A} (hc : c ≠ 0) (hd : ExactDev a (Above c)) :
    IsNoetherianRing A ∧ ExactDev (a+1) (Ideal A) := by
  obtain ⟨ha,hu⟩ := upper h
  rw [← succ_eq_add_one, ExactDev, below_succ_iff]
  exact ⟨ha,hu,not_dev_of_chain _ (powers_anti c) hd (layer c hc)⟩

end Above
end RingResearch
end


/- Source: RingResearch/Frame.lean -/
section
/-!
# Coordinates on a twisted direct sum and on its opposite ring
-/

namespace RingResearch

open Set MulOpposite

class Binary (G : Type) [AddCommGroup G] : Prop where
  twice : ∀ g : G, g + g = 0
  closure : ∀ s : Finset G, ∃ U : Finset G, s ⊆ U ∧ 0 ∈ U ∧ ∀ g ∈ U, ∀ h ∈ U, g+h ∈ U

attribute [simp] Binary.twice

variable {G H A : Type} [AddCommGroup G] [CommRing H] [Ring A]

structure Action (G H : Type) [AddCommGroup G] [CommRing H] where
  act : G → H ≃+* H
  act_zero : ∀ x, act 0 x = x
  act_add : ∀ g h x, act (g+h) x = act g (act h x)

namespace Action
variable (α : Action G H)
@[simp] theorem twice [Binary G] (g : G) (x : H) : α.act g (α.act g x) = x := by
  rw [← α.act_add, Binary.twice, α.act_zero]

theorem dvd_iff (g : G) (x y : H) : α.act g x ∣ α.act g y ↔ x ∣ y := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨(α.act g).symm w,(α.act g).injective (by rw [map_mul, RingEquiv.apply_symm_apply, hw])⟩
  · exact fun h => map_dvd _ h

end Action

/-- Divisors in a single free orbit, generating all nonzero elements up to units. -/
structure Roots (α : Action G H) where
  c : G → H
  prime : ∀ g, Prime (c g)
  shift : ∀ g h, α.act g (c h) = c (g+h)
  distinct : ∀ {g h}, g ≠ h → ¬ c g ∣ c h
  residue : ∀ b x, ¬ c b ∣ x → ∃ y, c b ∣ 1-y*x
  factor : ∀ x : H, x ≠ 0 → ∃ u : H, IsUnit u ∧ ∃ l : List G, x = u * (l.map c).prod

/-- A coordinate is written on the left in `term g x`. -/
structure Frame (α : Action G H) (A : Type) [Ring A] where
  C : G → G → H
  C_zero : ∀ g, C 0 g = 1
  zero_C : ∀ g, C g 0 = 1
  coeff : G → A →+ H
  term : G → H → A
  ext : ∀ {x y}, (∀ g, coeff g x = coeff g y) → x = y
  finite : ∀ x, ∃ s : Finset G, ∀ g, g ∉ s → coeff g x = 0
  same : ∀ g x, coeff g (term g x) = x
  other : ∀ {g h}, g ≠ h → ∀ x, coeff g (term h x) = 0
  one : term 0 1 = 1
  mul : ∀ g h x y, term g x * term h y = term (g+h) (x * α.act g y * C g h)

namespace Frame

variable {α : Action G H} (E : Frame α A)

@[simp] theorem term_zero (g : G) : E.term g 0 = 0 := by
  apply E.ext
  intro h
  by_cases hh : h = g
  · subst h; rw [E.same, map_zero]
  · rw [E.other hh, map_zero]

theorem term_add (g : G) (x y : H) : E.term g (x+y) = E.term g x + E.term g y := by
  apply E.ext
  intro h
  rw [map_add]
  by_cases hh : h = g
  · subst h; rw [E.same, E.same, E.same]
  · rw [E.other hh, E.other hh, E.other hh, zero_add]

theorem term_inj (g : G) : Function.Injective (E.term g) := by
  intro x y h
  simpa only [E.same] using congrArg (E.coeff g) h

def scalar : H →+* A where
  toFun := E.term 0
  map_one' := E.one
  map_zero' := E.term_zero _
  map_add' := E.term_add _
  map_mul' x y := by rw [E.mul, zero_add, α.act_zero, E.C_zero, mul_one]

theorem scalar_inj : Function.Injective E.scalar := E.term_inj _

theorem scalar_term (x : H) (g : G) (y : H) :
    E.scalar x * E.term g y = E.term g (x*y) := by
  change E.term 0 x * _ = _
  rw [E.mul, zero_add, α.act_zero, E.C_zero, mul_one]

theorem term_scalar (g : G) (x y : H) :
    E.term g x * E.scalar y = E.term g (x * α.act g y) := by
  change _ * E.term 0 y = _
  rw [E.mul, add_zero, E.zero_C, mul_one]

theorem expand (x : A) (s : Finset G) (hs : ∀ g, g ∉ s → E.coeff g x = 0) :
    (∑ g ∈ s, E.term g (E.coeff g x)) = x := by
  classical
  apply E.ext
  intro h
  rw [map_sum]
  by_cases hh : h ∈ s
  · rw [Finset.sum_eq_single_of_mem h hh (fun g _ hg => E.other (Ne.symm hg) _), E.same]
  · rw [hs h hh, Finset.sum_eq_zero (fun g hg => E.other (show h ≠ g from
        fun h' => hh (h' ▸ hg)) _)]

theorem induction {P : A → Prop} (x : A) (hzero : P 0)
    (hadd : ∀ u v, P u → P v → P (u+v)) (hsingle : ∀ g b, P (E.term g b)) : P x := by
  classical
  obtain ⟨s,hs⟩ := E.finite x
  rw [← E.expand x s hs]
  exact Finset.sum_induction _ _ hadd hzero (fun _ _ => hsingle _ _)

theorem coeff_scalar (g : G) (b : H) (x : A) :
    E.coeff g (E.scalar b * x) = b * E.coeff g x := by
  induction x using E.induction with
  | hzero => simp
  | hadd u v hu hv => rw [mul_add, map_add, hu, hv, map_add, mul_add]
  | hsingle h y =>
    rw [E.scalar_term]
    by_cases h' : g = h
    · subst h; rw [E.same, E.same]
    · rw [E.other h', E.other h', mul_zero]

theorem coeff_mul_term (g h : G) (b : H) (x : A) :
    E.coeff (g+h) (E.term g b * x) =
      b * α.act g (E.coeff h x) * E.C g h := by
  induction x using E.induction with
  | hzero => simp
  | hadd u v hu hv =>
    rw [mul_add, map_add, hu, hv, map_add, map_add, mul_add, add_mul]
  | hsingle i t =>
    rw [E.mul]
    by_cases h' : h = i
    · subst i; rw [E.same, E.same]
    · rw [E.other (show g+h ≠ g+i from fun he => h' (add_left_cancel he)),
        E.other h', map_zero, mul_zero, zero_mul]

theorem coeff_mul_scalar (g : G) (b : H) (x : A) :
    E.coeff g (x * E.scalar b) = E.coeff g x * α.act g b := by
  induction x using E.induction with
  | hzero => simp
  | hadd u v hu hv => rw [add_mul, map_add, hu, hv, map_add, add_mul]
  | hsingle i t =>
    rw [E.term_scalar]
    by_cases h' : g = i
    · subst i; rw [E.same, E.same]
    · rw [E.other h', E.other h', zero_mul]

/-- Passing to the opposite ring changes both the order of the two indices
and the place at which the structure constant must be evaluated. -/
def opposite [Binary G] : Frame α Aᵐᵒᵖ where
  C g h := α.act (g+h) (E.C h g)
  C_zero g := by rw [E.zero_C, map_one]
  zero_C g := by rw [E.C_zero, map_one]
  coeff g := (α.act g).toAddEquiv.toAddMonoidHom.comp
    ((E.coeff g).comp opAddEquiv.symm.toAddMonoidHom)
  term g x := op (E.term g (α.act g x))
  ext := by
    intro x y h
    apply unop_injective
    apply E.ext
    exact fun g => (α.act g).injective (h g)
  finite x := by
    obtain ⟨s,hs⟩ := E.finite x.unop
    refine ⟨s, fun g hg => ?_⟩
    change α.act g (E.coeff g x.unop) = 0
    rw [hs g hg,map_zero]
  same g x := by
    change α.act g (E.coeff g (E.term g (α.act g x))) = x
    rw [E.same,α.twice]
  other := by
    intro g h hne x
    change α.act g (E.coeff g (E.term h (α.act h x))) = 0
    rw [E.other hne,map_zero]
  one := by rw [map_one,E.one,op_one]
  mul g h x y := by
    rw [← op_mul, E.mul, add_comm h g, map_mul, α.twice, map_mul]
    rw [show α.act (g+h) (α.act g y) = α.act h y by
      rw [add_comm g h, α.act_add, α.twice]]
    rw [add_comm g h, α.act_add h g x, mul_comm (α.act h y)]

@[simp] theorem op_C [Binary G] (g h : G) :
    E.opposite.C g h = α.act (g+h) (E.C h g) := rfl

@[simp] theorem op_scalar [Binary G] (x : H) :
    E.opposite.scalar x = op (E.scalar x) := by
  change op (E.term 0 (α.act 0 x)) = op (E.term 0 x)
  rw [α.act_zero]

end Frame
end RingResearch
end


/- Source: RingResearch/Fibers.lean -/
section
/-!
# The special principal quotients

The residue calculation is stated in terms of divisibility. This avoids
identifying the different residue fields. No centrality hypothesis is used.
-/

namespace RingResearch

variable {G H A : Type} [AddCommGroup G] [CommRing H] [Ring A]
  {α : Action G H}

theorem prime_no_prod {ι : Type} {p : H} (hp : Prime p) (f : ι → H)
    (s : Finset ι) (h : ∀ i ∈ s, ¬p ∣ f i) : ¬p ∣ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact hp.not_dvd_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,hp.dvd_mul]
    exact fun he => he.elim (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

namespace Frame

variable (E : Frame α A) (D : Roots α) (b : G)

theorem term_mem (I : Above (E.scalar (D.c b))) (g : G) (x : H)
    (h : D.c (g+b) ∣ x) : E.term g x ∈ I.val := by
  obtain ⟨z,rfl⟩ := h
  have hm := I.val.mul_mem_left (E.term g z) I.property
  rw [E.term_scalar,D.shift,mul_comm] at hm
  exact hm

theorem recover (I : Above (E.scalar (D.c b))) (g : G) (x : H)
    (hx : E.term g x ∈ I.val) (h : ¬D.c (g+b) ∣ x) : E.term g 1 ∈ I.val := by
  obtain ⟨y,hy⟩ := D.residue _ _ h
  have hm := I.val.mul_mem_left (E.scalar y) hx
  rw [E.scalar_term] at hm
  have hsum := I.val.add_mem (E.term_mem D b I g _ hy) hm
  rw [← E.term_add,sub_add_cancel] at hsum
  exact hsum

theorem isolate (I : Above (E.scalar (D.c b))) {x : A} (hx : x ∈ I.val)
    (g : G) (h : ¬D.c (g+b) ∣ E.coeff g x) : E.term g 1 ∈ I.val := by
  classical
  obtain ⟨s,hs⟩ := E.finite x
  have hg : g ∈ s := by
    by_contra hg
    exact h ((hs g hg).symm ▸ dvd_zero _)
  let F (i : G) := D.c (i+b)
  let q := ∏ i ∈ s.erase g, F i
  have hq : ¬D.c (g+b) ∣ q := by
    apply prime_no_prod (D.prime _)
    intro i hi
    exact D.distinct fun he => (Finset.mem_erase.mp hi).1 (add_right_cancel he.symm)
  have hq' : ¬D.c (g+b) ∣ q * E.coeff g x :=
    fun hd => ((D.prime _).dvd_or_dvd hd).elim hq h
  apply E.recover D b I g _ _ hq'
  have hm := I.val.mul_mem_left (E.scalar q) hx
  rw [← E.expand x s hs,Finset.mul_sum, ← Finset.add_sum_erase _ _ hg, E.scalar_term] at hm
  have hrest : (∑ i ∈ s.erase g, E.scalar q * E.term i (E.coeff i x)) ∈ I.val := by
    apply Submodule.sum_mem
    intro i hi
    rw [E.scalar_term]
    exact E.term_mem D b I i _ (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem F hi) _)
  simpa only [add_sub_cancel_right] using I.val.sub_mem hm hrest

theorem mem_iff (I : Above (E.scalar (D.c b))) (x : A) :
    x ∈ I.val ↔ ∀ g, ¬D.c (g+b) ∣ E.coeff g x → E.term g 1 ∈ I.val := by
  refine ⟨fun hx g hg => E.isolate D b I hx g hg, ?_⟩
  intro h
  obtain ⟨s,hs⟩ := E.finite x
  rw [← E.expand x s hs]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : D.c (i+b) ∣ E.coeff i x
  · exact E.term_mem D b I i _ hi
  have hm := I.val.mul_mem_left (E.scalar (E.coeff i x)) (h i hi)
  rwa [E.scalar_term,mul_one] at hm

/-- This is the exact vanishing criterion needed for the submodule lattice. -/
def Law (l : G → ℕ) (r : ℕ → ℕ → Prop) : Prop :=
  ∀ s g, (¬ D.c (s+g+b) ∣ E.C s g) ↔ r (l (g+b)) (l (s+g+b))

variable {l : G → ℕ} {r : ℕ → ℕ → Prop}

theorem move (hlaw : E.Law D b l r) (I : Above (E.scalar (D.c b)))
    {g g' : G} (hg : E.term g 1 ∈ I.val) (he : r (l (g+b)) (l (g'+b))) :
    E.term g' 1 ∈ I.val := by
  have hm := I.val.mul_mem_left (E.term (g'-g) 1) hg
  rw [E.mul,sub_add_cancel,map_one,one_mul,one_mul] at hm
  have hw := hlaw (g'-g) g
  rw [sub_add_cancel] at hw
  exact E.recover D b I g' _ hm (hw.mpr he)

theorem onto_level (hl : Function.Surjective l) (i : ℕ) : ∃ g, l (g+b) = i := by
  obtain ⟨w,rfl⟩ := hl i
  exact ⟨w-b, by rw [sub_add_cancel]⟩

def record (hlaw : E.Law D b l r) (hl : Function.Surjective l)
    (I : Above (E.scalar (D.c b))) : Closed r :=
  ⟨{i | ∃ g, l (g+b) = i ∧ E.term g 1 ∈ I.val}, by
    rintro _ j ⟨g,rfl,hg⟩ h
    obtain ⟨w,rfl⟩ := onto_level b hl j
    exact ⟨w,rfl,E.move D b hlaw I hg h⟩⟩

def recordMap (hlaw : E.Law D b l r) (hl : Function.Surjective l) (hr : ∀ i, r i i) :
    Above (E.scalar (D.c b)) ↪o Closed r := by
  refine OrderEmbedding.ofMapLEIff (E.record D b hlaw hl) ?_
  intro I J
  constructor
  · intro h x hx
    apply (E.mem_iff D b J x).mpr
    intro g hg
    have hrI : l (g+b) ∈ (E.record D b hlaw hl I).val :=
      ⟨g,rfl,E.isolate D b I hx g hg⟩
    obtain ⟨w,hw,hw'⟩ := h hrI
    exact E.move D b hlaw J hw' (by rw [hw]; exact hr _)
  · rintro h i ⟨g,hg,hg'⟩
    exact ⟨g,hg,h hg'⟩

def allowed (S : Closed r) (l : G → ℕ) (x : A) : Prop :=
  ∀ g, ¬ D.c (g+b) ∣ E.coeff g x → l (g+b) ∈ S.val

theorem allowed_zero (S : Closed r) : E.allowed D b S l 0 :=
  fun g h => (h (by rw [map_zero]; exact dvd_zero _)).elim

theorem allowed_add (S : Closed r) {x y : A}
    (hx : E.allowed D b S l x) (hy : E.allowed D b S l y) : E.allowed D b S l (x+y) := by
  intro g h
  rw [map_add] at h
  by_cases he : D.c (g+b) ∣ E.coeff g x
  · exact hy g (fun h' => h (dvd_add he h'))
  · exact hx g he

theorem allowed_mul (hlaw : E.Law D b l r) (S : Closed r) (u : A) {x : A}
    (hx : E.allowed D b S l x) : E.allowed D b S l (u*x) := by
  induction u using E.induction with
  | hzero => rw [zero_mul]; exact E.allowed_zero D b S
  | hadd u v hu hv => rw [add_mul]; exact E.allowed_add D b S hu hv
  | hsingle s t =>
    intro i hi
    obtain ⟨g,rfl⟩ : ∃ g, s+g = i := ⟨i-s, by rw [add_comm, sub_add_cancel]⟩
    rw [E.coeff_mul_term] at hi
    apply S.property (l (g+b)) _ _ ((hlaw s g).mp (fun h => hi (dvd_mul_of_dvd_right h _)))
    apply hx g
    intro hd
    have hd' := (α.dvd_iff s _ _).mpr hd
    rw [D.shift,← add_assoc] at hd'
    exact hi (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd' _) _)

def ofClosed (hlaw : E.Law D b l r) (S : Closed r) : Above (E.scalar (D.c b)) := by
  let I : Ideal A :=
    { carrier := {x | E.allowed D b S l x}
      zero_mem' := E.allowed_zero D b S
      add_mem' := E.allowed_add D b S
      smul_mem' := fun u _ h => E.allowed_mul D b hlaw S u h }
  refine ⟨I,?_⟩
  change E.allowed D b S l (E.term 0 (D.c b))
  intro g h
  by_cases hg : g = 0
  · subst g; rw [E.same,zero_add] at h; exact (h dvd_rfl).elim
  · rw [E.other hg] at h; exact (h (dvd_zero _)).elim

theorem unit_of_level (hlaw : E.Law D b l r) (S : Closed r) (g : G) :
    E.term g 1 ∈ (E.ofClosed D b hlaw S).val ↔ l (g+b) ∈ S.val := by
  change E.allowed D b S l (E.term g 1) ↔ _
  constructor
  · intro h
    exact h g (by rw [E.same]; exact (D.prime _).not_dvd_one)
  · intro h w hw
    by_cases he : w = g
    · subst w; exact h
    rw [E.other he] at hw
    exact (hw (dvd_zero _)).elim

def realizeMap (hlaw : E.Law D b l r) (hl : Function.Surjective l) :
    Closed r ↪o Above (E.scalar (D.c b)) := by
  refine OrderEmbedding.ofMapLEIff (E.ofClosed D b hlaw) ?_
  intro S T
  constructor
  · intro h i hi
    obtain ⟨g,rfl⟩ := onto_level b hl i
    exact (E.unit_of_level D b hlaw T g).mp (h ((E.unit_of_level D b hlaw S g).mpr hi))
  · intro h x hx g hg
    exact h (hx g hg)

end Frame
end RingResearch
end


/- Source: RingResearch/Crossing.lean -/
section
/-!
# Intersection of a nonzero ideal with the coefficient ring

Projection away from the identity component has smaller rank at a finite
stage. Injectivity of right multiplication gives a nonzero scalar.
-/

namespace RingResearch.Frame

variable {G H A : Type} [AddCommGroup G] [CommRing H] [Ring A]
  {α : Action G H} (E : Frame α A)

noncomputable def build (U : Finset G) (v : U → H) : A :=
  ∑ g : U, E.term g.val (v g)

theorem coeff_build (U : Finset G) (v : U → H) (g : U) :
    E.coeff g.val (E.build U v) = v g := by
  classical
  rw [build, map_sum, Fintype.sum_eq_single g (fun h hne =>
    E.other (show g.val ≠ h.val from fun he => hne (Subtype.ext he.symm)) _), E.same]

theorem build_add (U : Finset G) (v w : U → H) :
    E.build U (v+w) = E.build U v + E.build U w := by
  simp only [build, Pi.add_apply, E.term_add, Finset.sum_add_distrib]

theorem build_smul (U : Finset G) (b : H) (v : U → H) :
    E.build U (b • v) = E.scalar b * E.build U v := by
  simp only [build, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, E.scalar_term]

theorem build_support (U : Finset G) (hu : ∀ g ∈ U, ∀ h ∈ U, g+h ∈ U)
    (x : A) (hx : ∀ g, g ∉ U → E.coeff g x = 0) (v : U → H) (k : G) (hk : k ∉ U) :
    E.coeff k (E.build U v * x) = 0 := by
  rw [build, Finset.sum_mul, map_sum]
  apply Finset.sum_eq_zero
  intro g _
  rw [← E.expand x U hx, Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro h hh
  rw [E.mul]
  exact E.other (show k ≠ g.val+h from fun he => hk (he ▸ hu _ g.property h hh)) _

noncomputable def reduced (U : Finset G) (x : A) :
    (U → H) →ₗ[H] {i : U // i.val ≠ 0} → H where
  toFun v i := E.coeff i.val.val (E.build U v * x)
  map_add' v w := by
    funext i
    rw [E.build_add,add_mul,map_add]
    rfl
  map_smul' b v := by
    funext i
    rw [E.build_smul,mul_assoc,E.coeff_scalar]
    rfl

theorem crossing [Binary G] [Nontrivial H] [IsDomain A] (I : Ideal A) (hi : I ≠ ⊥) :
    ∃ b : H, b ≠ 0 ∧ E.scalar b ∈ I := by
  classical
  obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff I).mp hi
  obtain ⟨s,hs⟩ := E.finite x
  obtain ⟨U,hsub,hzero,hu⟩ := Binary.closure s
  have hs' : ∀ g, g ∉ U → E.coeff g x = 0 := fun g hg => hs g fun h => hg (hsub h)
  let F := E.reduced U x
  have hni : ¬Function.Injective F := fun hinj =>
    (Fintype.card_subtype_lt (p := fun i : U => i.val ≠ 0)
      (x := ⟨0,hzero⟩) (fun h => h rfl)).not_ge (card_le_of_injective H F hinj)
  rw [injective_iff_map_eq_zero] at hni
  obtain ⟨v,hv⟩ := not_forall.mp hni
  obtain ⟨hF,hv⟩ := not_imp.mp hv
  let y := E.build U v * x
  have hscalar : E.scalar (E.coeff 0 y) = y := by
    apply E.ext
    intro g
    change E.coeff g (E.term 0 _) = _
    by_cases hg : g = 0
    · subst g; rw [E.same]
    rw [E.other hg]
    by_cases hgU : g ∈ U
    · exact (congrFun hF ⟨⟨g,hgU⟩,hg⟩).symm
    · exact (E.build_support U hu x hs' v g hgU).symm
  refine ⟨E.coeff 0 y,?_, hscalar.symm ▸ I.mul_mem_left (E.build U v) hx⟩
  intro h
  have hz : y = 0 := by rw [← hscalar,h,map_zero]
  have hz' : E.build U v = 0 :=
    mul_right_cancel₀ hne (show E.build U v * x = 0 * x by rw [zero_mul]; exact hz)
  exact hv (funext fun g => by rw [← E.coeff_build U v g,hz',map_zero]; rfl)

end RingResearch.Frame
end


/- Source: RingResearch/Twisted.lean -/
section
/-!
# The ring of a normalized, not necessarily invertible, factor system
-/

namespace RingResearch

variable {G H : Type} [AddCommGroup G] [CommRing H] {α : Action G H}

structure Twist (α : Action G H) where
  C : G → G → H
  C_zero : ∀ g, C 0 g = 1
  zero_C : ∀ g, C g 0 = 1
  cocycle : ∀ g h k, C g h * C (g+h) k = α.act g (C h k) * C g (h+k)

namespace Twist
noncomputable section

def Algebra (_ : Twist α) : Type := G →₀ H

variable (D : Twist α)

instance : AddCommGroup D.Algebra := inferInstanceAs (AddCommGroup (G →₀ H))

def single (g : G) (x : H) : D.Algebra := Finsupp.single g x

def asFun (x : D.Algebra) : G →₀ H := x

@[simp] theorem asFun_single (g : G) (x : H) :
    D.asFun (D.single g x) = Finsupp.single g x := rfl

theorem induction {P : D.Algebra → Prop} (x : D.Algebra) (hz : P 0)
    (ha : ∀ u v, P u → P v → P (u+v)) (hs : ∀ g b, P (D.single g b)) : P x :=
  Finsupp.induction_linear (motive := P) (D.asFun x) hz ha hs

def mTerm (g : G) : H →+ ((G →₀ H) →+ (G →₀ H)) where
  toFun x := Finsupp.liftAddHom fun h =>
    (Finsupp.singleAddHom (g+h)).comp <|
      (AddMonoidHom.mulRight (D.C g h)).comp <|
        (AddMonoidHom.mulLeft x).comp (α.act g).toAddEquiv.toAddMonoidHom
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    induction y using Finsupp.induction_linear with
    | zero => exact map_zero _
    | add x y hx hy => rw [map_add,hx,hy]; exact (map_add _ _ _).symm
    | single h b =>
      rw [Finsupp.liftAddHom_apply_single]
      change Finsupp.single (g+h) (0 * α.act g b * D.C g h) = 0
      rw [zero_mul,zero_mul,Finsupp.single_zero]
  map_add' x y := by
    apply AddMonoidHom.ext
    intro z
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero,map_zero]
    | add u v hu hv => rw [map_add,hu,hv]; exact (map_add _ _ _).symm
    | single h b =>
      rw [AddMonoidHom.add_apply, Finsupp.liftAddHom_apply_single,
        Finsupp.liftAddHom_apply_single,Finsupp.liftAddHom_apply_single]
      change Finsupp.single (g+h) ((x+y) * α.act g b * D.C g h) =
        Finsupp.single (g+h) (x * α.act g b * D.C g h) +
        Finsupp.single (g+h) (y * α.act g b * D.C g h)
      rw [add_mul,add_mul,Finsupp.single_add]

def multiply : (G →₀ H) →+ (G →₀ H) →+ (G →₀ H) :=
  Finsupp.liftAddHom D.mTerm

instance : Mul D.Algebra where
  mul x y := D.multiply (D.asFun x) (D.asFun y)

instance : One D.Algebra where
  one := D.single 0 1

theorem mul_single (g h : G) (x y : H) :
    D.single g x * D.single h y = D.single (g+h) (x * α.act g y * D.C g h) := by
  change D.multiply (Finsupp.single g x) (Finsupp.single h y) =
    Finsupp.single (g+h) (x * α.act g y * D.C g h)
  rw [multiply, Finsupp.liftAddHom_apply_single,mTerm]
  exact Finsupp.liftAddHom_apply_single _ h y

instance : NonUnitalNonAssocRing D.Algebra where
  zero_mul x := congrArg (fun f : (G →₀ H) →+ (G →₀ H) => f (D.asFun x))
    (map_zero D.multiply)
  mul_zero x := map_zero (D.multiply (D.asFun x))
  left_distrib x y z := map_add (D.multiply (D.asFun x)) (D.asFun y) (D.asFun z)
  right_distrib x y z := congrArg (fun f : (G →₀ H) →+ (G →₀ H) => f (D.asFun z))
    (map_add D.multiply (D.asFun x) (D.asFun y))

theorem assoc_single (g h k : G) (x y z : H) :
    D.single g x * D.single h y * D.single k z =
      D.single g x * (D.single h y * D.single k z) := by
  simp only [D.mul_single, add_assoc, α.act_add, map_mul]
  congr 1
  calc
    _ = x * α.act g y * α.act g (α.act h z) * (D.C g h * D.C (g+h) k) := by ac_rfl
    _ = _ := by rw [D.cocycle]; ac_rfl

theorem assoc (x y z : D.Algebra) : x*y*z=x*(y*z) := by
  induction x using D.induction with
  | hz => simp
  | ha u v hu hv => rw [add_mul,add_mul,hu,hv,add_mul]
  | hs g a =>
    induction y using D.induction with
    | hz => simp
    | ha u v hu hv => rw [mul_add,add_mul,hu,hv,add_mul,mul_add]
    | hs h b =>
      induction z using D.induction with
      | hz => simp
      | ha u v hu hv => rw [mul_add,hu,hv,mul_add,mul_add]
      | hs k c => exact D.assoc_single _ _ _ _ _ _

instance : Ring D.Algebra where
  mul_assoc := D.assoc
  one_mul x := by
    change D.single 0 1 * x = x
    induction x using D.induction with
    | hz => rw [mul_zero]
    | ha u v hu hv => rw [mul_add,hu,hv]
    | hs g b => rw [D.mul_single,D.C_zero,one_mul,mul_one,zero_add,α.act_zero]
  mul_one x := by
    change x * D.single 0 1 = x
    induction x using D.induction with
    | hz => rw [zero_mul]
    | ha u v hu hv => rw [add_mul,hu,hv]
    | hs g b => rw [D.mul_single,D.zero_C,map_one,mul_one,mul_one,add_zero]

def frame : Frame α D.Algebra where
  C := D.C
  C_zero := D.C_zero
  zero_C := D.zero_C
  term := D.single
  coeff g := Finsupp.applyAddHom g
  ext := fun {_ _} h => Finsupp.ext h
  finite x := ⟨(D.asFun x).support,fun _ h => Finsupp.notMem_support_iff.mp h⟩
  same _ _ := Finsupp.single_eq_same
  other := fun hne _ => Finsupp.single_eq_of_ne hne
  one := rfl
  mul := D.mul_single

end
end Twist
end RingResearch
end


/- Source: RingResearch/Formula.lean -/
section
/-!
# The dimension formula under an explicit hypothesis on structure constants
-/

namespace RingResearch

variable {G H A X : Type} [AddCommGroup G] [CommRing H] [Ring A] [PartialOrder X]
  {α : Action G H} {a : Ord}

structure Levels (G : Type) [AddCommGroup G] where
  l : G → ℕ
  onto : Function.Surjective l
  base : l 0 = 0
  finite : ∀ n, {g | l g ≤ n}.Finite
  max_add : ∀ g h, l (g+h) ≤ max (l g) (l h)

namespace Frame

variable (E : Frame α A) (D : Roots α) (L : Levels G)

theorem drop_twice [Binary G] (s g b : G) : s+g+b+s = g+b := by
  rw [add_assoc s g b, add_comm s (g+b), add_assoc, Binary.twice, add_zero]

theorem scalar_cover [Binary G] [Nontrivial H] [IsDomain A]
    (h : ∀ b, Bound a (Above (E.scalar (D.c b)))) (I : Ideal A) (hi : I ≠ ⊥) :
    ∃ x ∈ I, Bound a (Above x) := by
  obtain ⟨x,hx,hm⟩ := E.crossing I hi
  obtain ⟨u,hu,s,hs⟩ := D.factor x hx
  rw [hs,map_mul] at hm
  obtain ⟨v,hv⟩ := (hu.map E.scalar).exists_left_inv
  have hi' := I.mul_mem_left v hm
  rw [← mul_assoc,hv,one_mul] at hi'
  rw [map_list_prod, List.map_map] at hi'
  exact ⟨_,hi',Above.list (p := E.scalar ∘ D.c) h s⟩

theorem from_laws [Binary G] [Nontrivial H] [IsDomain A]
    (r : ℕ → ℕ → ℕ → Prop)
    (h : ∀ b, E.Law D b L.l (r (L.l b)))
    (hr : ∀ n i, r n i i)
    (hbd : ∀ n, Bound a (Closed (r n))) (hex : ExactDev a (Closed (r 0))) :
    IsNoetherianRing A ∧ ExactDev (a+1) (Ideal A) := by
  have hu : ∀ b, Bound a (Above (E.scalar (D.c b))) :=
    fun b => (hbd _).pull (E.recordMap D b (h b) L.onto (hr _))
  have hc : E.scalar (D.c 0) ≠ 0 := fun he =>
    (D.prime _).ne_zero (E.scalar_inj (he.trans (map_zero _).symm))
  have he : ExactDev a (Closed (r (L.l 0))) := by rw [L.base]; exact hex
  exact Above.conclude (E.scalar_cover D hu) hc
    (he.transfer (E.recordMap D 0 (h 0) L.onto (hr _)) (E.realizeMap D 0 (h 0) L.onto))

end Frame
end RingResearch
end


/- Source: RingResearch/Bits.lean -/
section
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
end


/- Source: GD6/Basic.lean -/
section
namespace RingResearch.GD
open Set
abbrev Point := {x : ℕ × ℕ // x.1 ≤ x.2}
def u (x : Point) := x.val.1
def v (x : Point) := x.val.2
theorem uv (x : Point) : u x ≤ v x := x.property
theorem le_iff (x y : Point) : x ≤ y ↔ u x ≤ u y ∧ v x ≤ v y := Iff.rfl
def dst (x y : Point) := max (v x - v y) (if u x > u y then 1 else 0)
theorem dst_triangle (x y z : Point) : dst x z ≤ dst x y + dst y z := by
  unfold dst
  split_ifs <;> omega

theorem dst_zero (x y : Point) : dst x y = 0 ↔ x ≤ y := by
  rw [le_iff]; unfold dst; split <;> omega

def code (x : Point) := v x * v x + (v x - u x)
theorem code_lt {x y : Point} (h : v x < v y) : code x < code y := by
  have h' := Nat.mul_le_mul h h
  change (v x + 1) * (v x + 1) ≤ v y * v y at h'
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at h'
  unfold code
  omega

theorem code_le (x y : Point) :
    code x ≤ code y ↔ v x < v y ∨ (v x = v y ∧ u y ≤ u x) := by
  rcases lt_trichotomy (v x) (v y) with h | h | h
  · exact iff_of_true (code_lt h).le (.inl h)
  · have := uv x
    have := uv y
    unfold code
    rw [h]
    omega
  · have := code_lt h
    omega

structure Chart where
  xi : ℕ ≃ Point
  ord : ∀ i j, i ≤ j ↔ v (xi i) < v (xi j) ∨
    (v (xi i) = v (xi j) ∧ u (xi j) ≤ u (xi i))

theorem exists_chart : Nonempty Chart := by
  have hi : Function.Injective code := by
    intro x y h
    have h₁ := (code_le x y).mp h.le
    have h₂ := (code_le y x).mp h.ge
    exact le_antisymm ((le_iff x y).mpr (by omega)) ((le_iff y x).mpr (by omega))
  let : Infinite Point := Infinite.of_injective
    (fun n : ℕ => (⟨(0,n),Nat.zero_le _⟩ : Point)) (fun _ _ h => congrArg v h)
  let : Infinite (range code) := (infinite_range_of_injective hi).to_subtype
  let e := Nat.Subtype.orderIsoOfNat (range code)
  let b := Equiv.ofInjective code hi
  let ξ : ℕ ≃ Point := e.toEquiv.trans b.symm
  have hξ (n : ℕ) : code (ξ n) = (e n).val := congrArg Subtype.val (b.apply_symm_apply (e n))
  refine ⟨⟨ξ, fun i j => ?_⟩⟩
  rw [← code_le, hξ, hξ]
  exact e.le_iff_le.symm

namespace Chart
variable (p : Chart)
def d (i j : ℕ) := dst (p.xi i) (p.xi j)
@[simp] theorem d_self (i : ℕ) : p.d i i = 0 := (dst_zero _ _).mpr le_rfl
theorem triangle (i j k : ℕ) : p.d i k ≤ p.d i j + p.d j k := dst_triangle _ _ _
def LeftEdge (a i j : ℕ) : Prop := p.d j i + p.d i a = p.d j a
def RightEdge (a i j : ℕ) : Prop := p.d a i + p.d i j = p.d a j
theorem origin : v (p.xi 0) = 0 ∧ u (p.xi 0) = 0 := by
  obtain ⟨n, hn⟩ := p.xi.surjective ⟨(0,0), le_rfl⟩
  have h := (p.ord 0 n).mp (Nat.zero_le _)
  rw [hn] at h
  have := uv (p.xi 0)
  simp only [v,u] at *
  omega
theorem to_zero (i : ℕ) : p.d i 0 = v (p.xi i) := by
  have := uv (p.xi i)
  rw [d,dst,p.origin.1,p.origin.2]
  split <;> omega
theorem from_zero (i : ℕ) : p.d 0 i = 0 := by
  rw [d,dst,p.origin.1,p.origin.2]
  split <;> omega
theorem left_zero {i j : ℕ} : p.LeftEdge 0 i j ↔ i ≤ j := by
  rw [LeftEdge,to_zero,to_zero,p.ord,d,dst]
  split <;> omega
theorem right_zero {i j : ℕ} : p.RightEdge 0 i j ↔ p.xi i ≤ p.xi j := by
  rw [RightEdge,from_zero,from_zero,zero_add,d,dst_zero]
end Chart
end RingResearch.GD
end


/- Source: GD6/Dimensions.lean -/
section
namespace RingResearch.GD
open Set
def intoGrid : Point ↪o Grid 2 := by
  refine OrderEmbedding.ofMapLEIff (fun x i => if i = 0 then u x else v x) ?_
  intro x y
  rw [le_iff]
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  · intro h i
    dsimp
    split
    · exact h.1
    · exact h.2

def tail (m : ℕ) : Ups Point :=
  ⟨{x | m ≤ u x}, fun _ _ h hm => le_trans hm h.1⟩
theorem anti : Antitone tail := fun _ _ h _ hx => le_trans h hx
def layer (m : ℕ) : Ups ℕ ↪o Icc (tail (m+1)) (tail m) := by
  let e : ℕ ↪o Point := OrderEmbedding.ofMapLEIff
    (fun n => (⟨(m,m+n),Nat.le_add_right _ _⟩ : Point)) (by
      intro i j
      change (m ≤ m ∧ m+i ≤ m+j) ↔ i ≤ j
      omega)
  refine Ups.iccLift e _ _ (anti m.le_succ) ?_
  intro n
  change m ≤ m ∧ ¬m+1 ≤ m
  exact ⟨le_rfl, Nat.not_succ_le_self _⟩

theorem point_acc : WellFoundedGT (Ups Point) := by
  have := Grid.acc 2
  exact (Ups.lift intoGrid).wellFoundedGT

theorem point_dim : ExactDev 2 (Ups Point) := by
  have hd : ExactDev 2 (Ups (Grid 2)) := by simpa using Grid.dimension 2
  refine ⟨hd.1.pull (Ups.lift intoGrid), ?_⟩
  rw [← one_add_one_eq_two, ← Order.succ_eq_add_one, below_succ_iff]
  exact not_dev_of_chain tail anti ups_nat layer

namespace Chart
variable (p : Chart)
def cut (a : ℕ) := p.xi.symm ⟨(0, v (p.xi a)+1),Nat.zero_le _⟩
theorem beyond {a i : ℕ} (hi : p.cut a ≤ i) : v (p.xi a) < v (p.xi i) := by
  rw [p.ord,cut,Equiv.apply_symm_apply] at hi
  simp only [v] at *
  omega
theorem left_tail {a i j : ℕ} (hi : p.cut a ≤ i) (hij : i ≤ j) : p.LeftEdge a i j := by
  have := p.beyond hi
  have := p.beyond (hi.trans hij)
  rw [p.ord] at hij
  unfold LeftEdge d dst
  split_ifs <;> omega
def colour (a i : ℕ) := if u (p.xi a) > u (p.xi i) then 1 else 0
theorem right_tail {a i j : ℕ} (hi : p.cut a ≤ i) (he : p.colour a i = p.colour a j)
    (hij : p.xi i ≤ p.xi j) : p.RightEdge a i j := by
  have := p.beyond hi
  have h := (le_iff _ _).mp hij
  rw [RightEdge, d, d, d, (dst_zero _ _).mpr hij, add_zero]
  unfold dst
  unfold colour at he
  rw [he]
  omega

def leftMap (a : ℕ) :
    Closed (p.LeftEdge a) ↪o Set (Fin (p.cut a)) × Ups ℕ × Ups ℕ :=
  Closed.splitMap (Equiv.refl ℕ) (p.cut a) (fun _ => 0) (fun _ => Nat.zero_le _)
    (fun _ _ ha _ he => p.left_tail ha he)
def rightMap (a : ℕ) :
    Closed (p.RightEdge a) ↪o Set (Fin (p.cut a)) × Ups Point × Ups Point :=
  Closed.splitMap p.xi (p.cut a) (p.colour a) (fun _ => by unfold colour; split <;> decide)
    (fun _ _ ha hc he => p.right_tail ha hc he)
theorem left_bound (n : ℕ) : Bound 1 (Closed (p.LeftEdge n)) := by
  have : WellFoundedGT (Ups ℕ) := Ups.acc
  exact ⟨(p.leftMap n).wellFoundedGT,
    ((dev_of_wf _).prod (ups_nat.1.prod ups_nat.1)).pull (p.leftMap n)⟩
theorem right_bound (n : ℕ) : Bound 2 (Closed (p.RightEdge n)) := by
  have := point_acc
  exact ⟨(p.rightMap n).wellFoundedGT,
    ((dev_of_wf _).prod (point_dim.1.prod point_dim.1)).pull (p.rightMap n)⟩
theorem left_exact : ExactDev 1 (Closed (p.LeftEdge 0)) :=
  ups_nat.transfer (Closed.toUps (Equiv.refl ℕ) fun _ _ => p.left_zero)
    (Closed.ofUps (Equiv.refl ℕ) fun _ _ => p.left_zero)
theorem right_exact : ExactDev 2 (Closed (p.RightEdge 0)) :=
  point_dim.transfer (Closed.toUps p.xi fun _ _ => p.right_zero)
    (Closed.ofUps p.xi fun _ _ => p.right_zero)
end Chart
end RingResearch.GD
end


/- Source: GD6/Model.lean -/
section
namespace RingResearch
variable {G H A X : Type} [AddCommGroup G] [CommRing H] [Ring A] [PartialOrder X]
  {α : Action G H}
namespace Frame
variable (E : Frame α A) (D : Roots α) (L : Levels G) (p : GD.Chart)

/-- The exponent at position z vanishes exactly when equality holds in
the triangle inequality for z, z+g, z+g+h. -/
def Geodesic6 : Prop :=
  ∀ z g h, (¬D.c z ∣ E.C g h) ↔
    p.d (L.l z) (L.l (z+g)) + p.d (L.l (z+g)) (L.l (z+g+h)) =
      p.d (L.l z) (L.l (z+g+h))

theorem left_law6 [Binary G] (h : E.Geodesic6 D L p) (b : G) :
    E.Law D b L.l (p.LeftEdge (L.l b)) := by
  intro s g
  rw [h, drop_twice, show g+b+g = b by rw [add_comm g b, add_assoc, Binary.twice,add_zero]]
  rfl

theorem right_law6 [Binary G] (h : E.Geodesic6 D L p) (b : G) :
    E.opposite.Law D b L.l (p.RightEdge (L.l b)) := by
  intro s g
  rw [E.op_C, ← D.shift, α.dvd_iff, h]
  rw [add_comm b g, add_comm (g+b) s, add_assoc s g b]
  rfl
end Frame
end RingResearch

/-!
# Two sets of indeterminates

The variables y_g separate the components after localization. The outer
polynomial variables keep the ring a domain. Shifts permute only the y_g.
-/

namespace RingResearch.GD.Model

noncomputable section
open MvPolynomial

abbrev Inner := MvPolynomial Bits ℚ
abbrev B := MvPolynomial ℕ Inner

def shift (g : Bits) : Bits ≃ Bits where
  toFun h := h+g
  invFun h := h+g
  left_inv h := by change h + g + g = h; rw [add_assoc, Binary.twice,add_zero]
  right_inv h := by change h + g + g = h; rw [add_assoc, Binary.twice,add_zero]

def innerAct (g : Bits) := (renameEquiv ℚ (shift g)).toRingEquiv

theorem innerAct_zero : innerAct 0 = RingEquiv.refl Inner := by
  have he : shift 0 = Equiv.refl _ := Equiv.ext fun h => add_zero h
  rw [innerAct,he,renameEquiv_refl]
  rfl

theorem innerAct_add (g h : Bits) :
    innerAct (g+h) = (innerAct h).trans (innerAct g) := by
  have he : shift (g+h) = (shift h).trans (shift g) := by
    apply Equiv.ext
    intro i
    change i+(g+h) = i+h+g
    rw [add_comm g h,add_assoc]
  rw [innerAct,he,← renameEquiv_trans]
  rfl

def ρ : Action Bits B where
  act g := mapEquiv ℕ (innerAct g)
  act_zero x := by rw [innerAct_zero,mapEquiv_refl]; rfl
  act_add g h x := by rw [innerAct_add,← mapEquiv_trans]; rfl

def y (g : Bits) : B := C (X g)

theorem shift_y (g h : Bits) : ρ.act g (y h) = y (g+h) := by
  change mapEquiv ℕ (innerAct g) (C (X h)) = C (X (g+h))
  rw [mapEquiv_apply,map_C]
  change C (rename (shift g) (X h : Inner)) = C (X (g+h))
  rw [rename_X,add_comm g h]
  rfl

variable (p : Chart)

def dist (z w : Bits) : ℕ := p.d z.level w.level

def excess (g h z : Bits) : ℕ :=
  dist p z (z+g) + dist p (z+g) (z+g+h) - dist p z (z+g+h)

theorem excess_add (g h z : Bits) :
    excess p g h z + dist p z (z+g+h) =
      dist p z (z+g) + dist p (z+g) (z+g+h) :=
  Nat.sub_add_cancel (p.triangle _ _ _)

theorem level_strict {u v : Bits} (h : v.level < u.level) :
    (u+v).level = u.level := by
  have hh := Bits.max_add (u+v) v
  rw [add_assoc,Binary.twice,add_zero] at hh
  have hh' := Bits.max_add u v
  omega

theorem excess_support (g h z : Bits) (he : excess p g h z ≠ 0) :
    z.level ≤ max g.level h.level := by
  by_contra! ht
  have h₁ := level_strict (lt_of_le_of_lt (le_max_left _ _) ht)
  have h₂ := level_strict (show h.level < (z+g).level by
    rw [h₁]; exact lt_of_le_of_lt (le_max_right _ _) ht)
  apply he
  simp only [excess,dist,h₂,h₁,p.d_self,Nat.zero_add,Nat.sub_self]

def power (g h : Bits) : Bits →₀ ℕ :=
  Finsupp.onFinset (Bits.finite (max g.level h.level)).toFinset (excess p g h)
    (fun z hz => (Bits.finite _).mem_toFinset.mpr (excess_support p g h z hz))

theorem power_apply (g h z : Bits) : power p g h z = excess p g h z := rfl

theorem power_zero (g : Bits) : power p 0 g = 0 := by
  ext z
  simp [power_apply,excess,dist]

theorem zero_power (g : Bits) : power p g 0 = 0 := by
  ext z
  simp [power_apply,excess,dist]

theorem power_assoc (g h k : Bits) :
    power p g h + power p (g+h) k =
      Finsupp.mapDomain (shift g) (power p h k) + power p g (h+k) := by
  ext z
  rw [Finsupp.add_apply,Finsupp.add_apply,← Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.equivMapDomain_apply]
  change excess p g h z + excess p (g+h) k z = excess p h k (z+g) + excess p g (h+k) z
  have h₁ := excess_add p g h z
  have h₂ := excess_add p (g+h) k z
  have h₃ := excess_add p h k (z+g)
  have h₄ := excess_add p g (h+k) z
  simp only [← add_assoc] at h₁ h₂ h₃ h₄ ⊢
  omega

def factor (g h : Bits) : B := monomial (Bits.carry g h) (monomial (power p g h) 1)

theorem factor_ne (g h : Bits) : factor p g h ≠ 0 := by
  simp [factor,monomial_eq_zero]

theorem factor_zero (g : Bits) : factor p 0 g = 1 := by
  rw [factor,Bits.carry_zero,power_zero,monomial_zero',monomial_zero',map_one,map_one]

theorem zero_factor (g : Bits) : factor p g 0 = 1 := by
  rw [factor,Bits.zero_carry,zero_power,monomial_zero',monomial_zero',map_one,map_one]

theorem shift_factor (g h k : Bits) :
    ρ.act g (factor p h k) =
      monomial (Bits.carry h k) (monomial (Finsupp.mapDomain (shift g) (power p h k)) 1) := by
  change mapEquiv ℕ (innerAct g) (factor p h k) = _
  rw [factor,mapEquiv_apply,map_monomial]
  exact congrArg (monomial (Bits.carry h k)) (rename_monomial (shift g) _ (1 : ℚ))

theorem factor_assoc (g h k : Bits) :
    factor p g h * factor p (g+h) k = ρ.act g (factor p h k) * factor p g (h+k) := by
  rw [shift_factor]
  simp only [factor, monomial_mul_monomial, Bits.carry_assoc, power_assoc,one_mul]

theorem root_monomial (z : Bits) (u : Exps) (f : Inner) :
    y z ∣ monomial u f ↔ X z ∣ f := by
  classical
  rw [y,C_dvd_iff_dvd_coeff]
  constructor
  · intro h
    simpa only [coeff_monomial,ite_true] using h u
  · intro h i
    rw [coeff_monomial]
    split
    · exact h
    · exact dvd_zero _

theorem vanish (z g h : Bits) :
    (¬y z ∣ factor p g h) ↔
    p.d z.level (z+g).level + p.d (z+g).level (z+g+h).level =
      p.d z.level (z+g+h).level := by
  rw [factor, root_monomial, X_dvd_monomial, power_apply]
  simp only [one_ne_zero,false_or,not_not]
  have he := excess_add p g h z
  unfold dist at he
  omega

end
end RingResearch.GD.Model

/-!
# The multiplicative set avoiding all the selected variables
-/

namespace RingResearch.GD.Model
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
end RingResearch.GD.Model

/-!
# The localized coefficient ring
-/

namespace RingResearch.GD.Model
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

variable (p : Chart)

def twisted : Twist action where
  C g h := inc (factor p g h)
  C_zero g := by rw [factor_zero,map_one]
  zero_C g := by rw [zero_factor,map_one]
  cocycle g h k := by
    rw [act_inc,← map_mul,← map_mul,factor_assoc]

abbrev RingOf := (twisted p).Algebra

theorem law : (twisted p).frame.Geodesic6 roots Bits.levels p := by
  intro z g h
  change (¬inc (y z) ∣ inc (factor p g h)) ↔ _
  rw [div_inc]
  exact vanish p z g h

end
end RingResearch.GD.Model

namespace RingResearch.GD.Model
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

variable (p : Chart)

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
end RingResearch.GD.Model

/-!
# Clearing denominators on the correct side
-/

namespace RingResearch.GD.Model
noncomputable section

theorem common (f : Bits → H) (s : Finset Bits) :
    ∃ u : S, ∀ g ∈ s, ∃ b : B, f g * inc u.val = inc b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,fun g hg => (Finset.notMem_empty g hg).elim⟩
  | @insert g s _ ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨b,v,hv⟩ := denom (f g)
    refine ⟨u*v,?_⟩
    intro h hh
    change ∃ a, f h * inc (u.val * v.val) = inc a
    rw [map_mul]
    rcases Finset.mem_insert.mp hh with rfl | hh
    · exact ⟨b * u.val, by rw [mul_comm (inc u.val),← mul_assoc,hv,map_mul]⟩
    · obtain ⟨c,hc⟩ := hu h hh
      exact ⟨c * v.val, by rw [← mul_assoc,hc,map_mul]⟩

variable (p : Chart)

def polySum (s : Finset Bits) (f : Bits → B) : RingOf p :=
  ∑ g ∈ s, (twisted p).frame.term g (inc (f g))

theorem as_sum (x : RingOf p) (hx : x ≠ 0)
    (hi : ∀ g, ∃ b : B, (twisted p).frame.coeff g x = inc b) :
    ∃ s : Finset Bits, ∃ f : Bits → B, s.Nonempty ∧ (∀ g ∈ s, f g ≠ 0) ∧
      x = polySum p s f := by
  classical
  obtain ⟨t,ht⟩ := (twisted p).frame.finite x
  choose f hf using hi
  let s := t.filter (fun g => f g ≠ 0)
  have hs : ∀ g, g ∉ s → (twisted p).frame.coeff g x = 0 := by
    intro g hg
    by_cases hg' : g ∈ t
    · have hf' : f g = 0 := by
        by_contra h
        exact hg (Finset.mem_filter.mpr ⟨hg',h⟩)
      rw [hf,hf',map_zero]
    · exact ht g hg'
  have he : x = polySum p s f := by
    rw [polySum,← (twisted p).frame.expand x s hs]
    exact Finset.sum_congr rfl fun g _ => by rw [hf]
  refine ⟨s,f,?_,fun g hg => (Finset.mem_filter.mp hg).2,he⟩
  apply Finset.nonempty_iff_ne_empty.mpr
  intro h
  exact hx (by rw [he,polySum,h,Finset.sum_empty])

theorem left_clear (x : RingOf p) :
    ∃ u : RingOf p, IsUnit u ∧ ∀ g, ∃ b, (twisted p).frame.coeff g (u*x) = inc b := by
  obtain ⟨s,hs⟩ := (twisted p).frame.finite x
  obtain ⟨u,hu⟩ := common (fun g => (twisted p).frame.coeff g x) s
  refine ⟨(twisted p).frame.scalar (inc u.val),(unit u).map _,?_⟩
  intro g
  rw [(twisted p).frame.coeff_scalar,mul_comm]
  by_cases hg : g ∈ s
  · exact hu g hg
  · exact ⟨0,by rw [hs g hg,zero_mul,map_zero]⟩

theorem right_clear (x : RingOf p) :
    ∃ u : RingOf p, IsUnit u ∧ ∀ g, ∃ b, (twisted p).frame.coeff g (x*u) = inc b := by
  obtain ⟨s,hs⟩ := (twisted p).frame.finite x
  obtain ⟨u,hu⟩ := common (fun g => action.act g ((twisted p).frame.coeff g x)) s
  refine ⟨(twisted p).frame.scalar (inc u.val),(unit u).map _,?_⟩
  intro g
  rw [(twisted p).frame.coeff_mul_scalar]
  by_cases hg : g ∈ s
  · obtain ⟨b,hb⟩ := hu g hg
    have he := congrArg (action.act g) hb
    rw [map_mul,action.twice,act_inc g b] at he
    exact ⟨ρ.act g b,he⟩
  · exact ⟨0,by rw [hs g hg,zero_mul,map_zero]⟩

end
end RingResearch.GD.Model

/-!
# Absence of zero divisors
-/

namespace RingResearch.GD.Model
noncomputable section

variable (p : Chart)

theorem part_eq (k : Bits) (f v : Bits → B) (g h : Bits) :
    (twisted p).frame.coeff k ((twisted p).frame.term g (inc (f g)) * (twisted p).frame.term h (inc (v h))) =
      inc (part p k f v (g,h)) := by
  rw [(twisted p).frame.mul]
  by_cases he : k = g+h
  · have hpart : part p k f v (g,h) = product p g h (f g) (v h) := ite_eq_left he
    rw [hpart,he,(twisted p).frame.same,act_inc,product,map_mul,map_mul]
    rfl
  · have hpart : part p k f v (g,h) = 0 := ite_eq_right he
    rw [(twisted p).frame.other he,hpart,map_zero]

theorem coeff_prod (k : Bits) (s t : Finset Bits) (f v : Bits → B) :
    (twisted p).frame.coeff k (polySum p s f * polySum p t v) =
      inc (∑ i ∈ s ×ˢ t, part p k f v i) := by
  rw [polySum,polySum,Finset.sum_mul, map_sum,Finset.sum_product,map_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.mul_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun h _ => part_eq p k f v g h

theorem integral_product {x w : RingOf p} (hx : x ≠ 0) (hw : w ≠ 0)
    (hf : ∀ g, ∃ b : B, (twisted p).frame.coeff g x = inc b)
    (hv : ∀ g, ∃ b : B, (twisted p).frame.coeff g w = inc b) : x*w ≠ 0 := by
  obtain ⟨s,f,hs,hf',ex⟩ := as_sum p x hx hf
  obtain ⟨t,v,ht,hv',ew⟩ := as_sum p w hw hv
  obtain ⟨k,hk⟩ := survives p hs ht hf' hv'
  intro he
  apply hk
  apply inj
  rw [← coeff_prod,← ex,← ew,he,map_zero,map_zero]

theorem nonzero_product {x w : RingOf p} (hx : x ≠ 0) (hw : w ≠ 0) : x*w ≠ 0 := by
  obtain ⟨u,hu,hf⟩ := left_clear p x
  obtain ⟨v,hv,hg⟩ := right_clear p w
  have h₁ : u*x ≠ 0 := fun h => hx (hu.mul_left_cancel (h.trans (mul_zero u).symm))
  have h₂ : w*v ≠ 0 := fun h => hw (hv.mul_right_cancel (h.trans (zero_mul v).symm))
  intro he
  apply integral_product p h₁ h₂ hf hg
  rw [mul_assoc,← mul_assoc x,he,zero_mul,mul_zero]

instance domain : IsDomain (RingOf p) := by
  rw [isDomain_iff_noZeroDivisors_and_nontrivial]
  constructor
  · refine ⟨?_⟩
    intro x v h
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr (Classical.byContradiction fun hv => nonzero_product p hx hv h)
  · exact nontrivial_of_ne ((twisted p).frame.scalar 0) ((twisted p).frame.scalar 1)
      (fun he => zero_ne_one ((twisted p).frame.scalar_inj he))

end
end RingResearch.GD.Model
end


/- Source: GD6/Rows.lean -/
section
namespace RingResearch.GD
structure Shift where
  x : Point
  h : ℕ

namespace Shift
def before (b a : Shift) := b.h < a.h ∨ b.h = a.h ∧ u b.x ≤ u a.x
def exp (a : Shift) (p : Point) := a.h + dst a.x p
def wt (a : Shift) := a.h + v a.x
def meet (a b : Shift) : Shift :=
  ⟨⟨(u a.x, max (v a.x) (b.wt-a.h)), (uv a.x).trans (le_max_left _ _)⟩, a.h⟩

theorem exp_meet {a b : Shift} (h : b.before a) (p : Point) :
    (a.meet b).exp p = max (a.exp p) (b.exp p) := by
  change a.h + max (max (v a.x) (b.wt-a.h) - v p) (if u a.x > u p then 1 else 0)
    = max (a.exp p) (b.exp p)
  unfold before at h
  unfold exp dst wt
  split_ifs <;> omega

theorem squeeze {a b : Shift} (h : b.before a) (p : Point) :
    b.exp p ≤ max (a.exp p) (b.wt - v p) := by
  unfold before at h
  unfold exp dst wt
  split_ifs <;> omega
theorem lower (a : Shift) (p : Point) : a.wt - v p ≤ a.exp p := by
  unfold exp wt dst
  omega
end Shift

variable {ι O : Type} [CommRing O] (π : ι → Point) (t : O)
def box (e : Point → ℕ) : Submodule O (ι →₀ O) where
  carrier := {r | ∀ i, t ^ e (π i) ∣ r i}
  zero_mem' := fun _ => dvd_zero _
  add_mem' := fun hf hg i => dvd_add (hf i) (hg i)
  smul_mem' := fun s _ hf i => dvd_mul_of_dvd_right (hf i) s
def row (a : Shift) := box π t a.exp

theorem dvd_max {m n : ℕ} {r : O} (hm : t^m ∣ r) (hn : t^n ∣ r) :
    t^(max m n) ∣ r := by
  rcases le_total m n with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem row_meet {a b : Shift} (h : b.before a) :
    row π t a ⊓ row π t b = row π t (a.meet b) := by
  apply le_antisymm
  · intro r hr i
    rw [Shift.exp_meet h]
    exact dvd_max t (hr.1 i) (hr.2 i)
  · intro r hr
    constructor
    · intro i
      apply dvd_trans _ (hr i)
      exact pow_dvd_pow _ (by rw [Shift.exp_meet h]; exact le_max_left _ _)
    · intro i
      apply dvd_trans _ (hr i)
      exact pow_dvd_pow _ (by rw [Shift.exp_meet h]; exact le_max_right _ _)

/-- The old summand of least weight works for *every* column at once. -/
theorem row_meet_sum {a : Shift} (S : Set Shift) (hne : S.Nonempty)
    (h : ∀ b ∈ S, b.before a) :
    ∃ b ∈ S, row π t a ⊓ (⨆ c ∈ S, row π t c) = row π t (a.meet b) := by
  classical
  have hw : ∃ n, ∃ c ∈ S, Shift.wt c = n := by
    obtain ⟨c,hc⟩ := hne
    exact ⟨_,c,hc,rfl⟩
  obtain ⟨b,hb,hmin⟩ := Nat.find_spec hw
  have hl : (⨆ c ∈ S, row π t c) ≤ box π t (fun p => b.wt - v p) := by
    refine iSup_le fun c => iSup_le fun hc => ?_
    have hbc : b.wt ≤ c.wt := hmin.trans_le (Nat.find_min' hw ⟨c,hc,rfl⟩)
    intro r hr i
    exact dvd_trans (pow_dvd_pow t ((Nat.sub_le_sub_right hbc _).trans (c.lower (π i)))) (hr i)
  refine ⟨b,hb,?_⟩
  rw [← row_meet π t (h b hb)]
  apply le_antisymm
  · refine le_inf inf_le_left ?_
    intro r hr i
    exact dvd_trans (pow_dvd_pow t (Shift.squeeze (h b hb) (π i)))
      (dvd_max t (hr.1 i) (hl hr.2 i))
  · exact inf_le_inf_left _ (le_iSup_of_le b (le_iSup_of_le hb le_rfl))

theorem single_box {e : Point → ℕ} {i : ι} {b : O} (hb : t^e (π i) ∣ b) :
    Finsupp.single i b ∈ box π t e := by
  classical
  intro j
  by_cases he : i = j
  · subst j; rwa [Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne (Ne.symm he)]; exact dvd_zero _

def a : Point := ⟨(0,2), by decide⟩
def b : Point := ⟨(1,1), by decide⟩
def c : Point := ⟨(1,2), by decide⟩

end RingResearch.GD
end


/- Source: GD6/Exact.lean -/
section
namespace RingResearch.GD
open Finset
theorem last_shift (s : Finset Shift) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, Shift.before b a := by
  classical
  obtain ⟨c,hc,hm⟩ := s.exists_max_image Shift.h hs
  let r := s.filter (fun b => b.h = c.h)
  obtain ⟨a,ha,hu⟩ := r.exists_max_image (fun b => u b.x)
    ⟨c,mem_filter.mpr ⟨hc,rfl⟩⟩
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  refine ⟨a,ha,fun b hb => ?_⟩
  rcases (hm b hb).lt_or_eq with h | h
  · exact .inl (h.trans_eq he.symm)
  · exact .inr ⟨h.trans he.symm,hu b (mem_filter.mpr ⟨hb,h⟩)⟩

end RingResearch.GD
end


/- Source: RingResearch/ModuleVersion.lean -/
section
/-!
# Direct comparison with the module-quotient definition

No dimension notion for the prime spectrum is used. Define the upper
bound again, this time recursively in terms of the actual successive
quotient modules. Prove equivalence and state both answers in that notation.
-/

namespace RingResearch
open Set Filter

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]

abbrev Section (U L : Submodule R M) := U ⧸ L.comap U.subtype

noncomputable def sectionIso {U L : Submodule R M} (h : L ≤ U) :
    Submodule R (Section U L) ≃o Icc L U := by
  let e := Submodule.MapSubtype.orderIso U
  let l : Submodule R U := L.comap U.subtype
  have he : (e l).val = L := by
    change Submodule.map U.subtype (L.comap U.subtype) = L
    rw [Submodule.map_comap_subtype,inf_eq_right.mpr h]
  let f (V : Ici l) : Icc L U :=
    ⟨(e V.val).val, he ▸ (show (e l).val ≤ (e V.val).val from e.monotone V.property),
      (e V.val).property⟩
  refine (Submodule.comapMkQRelIso l).trans (OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff f (fun _ _ => e.le_iff_le)) ?_)
  intro W
  obtain ⟨Z,hZ⟩ := e.surjective ⟨W.val,W.property.2⟩
  have hz : l ≤ Z := by
    apply e.le_iff_le.mp
    change (e l).val ≤ (e Z).val
    rw [he,hZ]
    exact W.property.1
  exact ⟨⟨Z,hz⟩,Subtype.ext (show (e Z).val = W.val from congrArg Subtype.val hZ)⟩

/-- At most a, directly on modules. The exceptional case below any
ordinal (including zero) is the zero module. -/
def KrullLE (R : Type) [Ring R] (a : Ord) (M : Type)
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ f : ℕ → Submodule R M, Antitone f →
    ∀ᶠ i in atTop, Subsingleton (Section (f i) (f (i+1))) ∨
      ∃ b : Iio a, KrullLE R b.val (Section (f i) (f (i+1)))
termination_by a
decreasing_by exact b.property

def KrullEq (R : Type) [Ring R] (a : Ord) (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  KrullLE R a M ∧ Nontrivial M ∧ ∀ b, b < a → ¬KrullLE R b M

theorem below_iso_iff {a : Ord} {X Y : Type} [PartialOrder X] [PartialOrder Y]
    (e : X ≃o Y) : Below a X ↔ Below a Y :=
  ⟨fun h => h.pull e.symm.toOrderEmbedding, fun h => h.pull e.toOrderEmbedding⟩

theorem krullLE_iff {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {a : Ord} :
    KrullLE R a M ↔ Dev a (Submodule R M) := by
  rw [KrullLE,dev_iff]
  apply forall_congr'
  intro f
  apply forall_congr'
  intro hf
  have hh (i : ℕ) :
      (Subsingleton (Section (f i) (f (i+1))) ∨
        ∃ b : Iio a, KrullLE R b.val (Section (f i) (f (i+1)))) ↔
      Below a (Icc (f (i+1)) (f i)) := by
    rw [← below_iso_iff (sectionIso (hf i.le_succ)),Below,Submodule.subsingleton_iff]
    apply or_congr_right
    constructor
    · rintro ⟨⟨b,hb⟩,h⟩
      exact ⟨b,hb,krullLE_iff.mp h⟩
    · rintro ⟨b,hb,h⟩
      exact ⟨⟨b,hb⟩,krullLE_iff.mpr h⟩
  exact ⟨fun h => h.mono (fun i hi => (hh i).mp hi),fun h => h.mono (fun i hi => (hh i).mpr hi)⟩
termination_by a
decreasing_by all_goals exact hb

theorem krullEq_iff {a : Ord} : KrullEq R a M ↔ ExactDev a (Submodule R M) := by
  rw [KrullEq,ExactDev, Below,Submodule.subsingleton_iff,krullLE_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hnt,hlt⟩ (hs | ⟨b,hb,hd⟩)
    · exact false_of_nontrivial_of_subsingleton M
    · exact hlt b hb (krullLE_iff.mpr hd)
  · intro h
    exact ⟨not_subsingleton_iff_nontrivial.mp (fun hs => h (.inl hs)),
      fun b hb hd => h (.inr ⟨b,hb,krullLE_iff.mp hd⟩)⟩

end RingResearch
end


/- Source: GD6/Ring.lean -/
section
namespace RingResearch.GD.Model
theorem ring_dimensions (p : Chart) :
    IsDomain (RingOf p) ∧ IsNoetherianRing (RingOf p) ∧ IsNoetherianRing (RingOf p)ᵐᵒᵖ ∧
    KrullEq (RingOf p) 2 (RingOf p) ∧ KrullEq (RingOf p)ᵐᵒᵖ 3 (RingOf p)ᵐᵒᵖ := by
  have hl := (twisted p).frame.from_laws roots Bits.levels p.LeftEdge
    ((twisted p).frame.left_law6 roots Bits.levels p (law p))
    (fun n i => by rw [Chart.LeftEdge, p.d_self, zero_add]) p.left_bound p.left_exact
  have hr := (twisted p).frame.opposite.from_laws roots Bits.levels p.RightEdge
    ((twisted p).frame.right_law6 roots Bits.levels p (law p))
    (fun n i => by rw [Chart.RightEdge, p.d_self, add_zero]) p.right_bound p.right_exact
  exact ⟨domain p, hl.1, hr.1, krullEq_iff.mpr (by simpa only [one_add_one_eq_two] using hl.2),
    krullEq_iff.mpr hr.2⟩

noncomputable def enumeration : Chart := Classical.choice exists_chart
theorem concrete :
    IsDomain (RingOf enumeration) ∧ IsNoetherianRing (RingOf enumeration) ∧
    IsNoetherianRing (RingOf enumeration)ᵐᵒᵖ ∧
    KrullEq (RingOf enumeration) 2 (RingOf enumeration) ∧
    KrullEq (RingOf enumeration)ᵐᵒᵖ 3 (RingOf enumeration)ᵐᵒᵖ :=
  ring_dimensions enumeration

theorem noncommutative (p : Chart) : ∃ x y : RingOf p, x*y ≠ y*x := by
  obtain ⟨g,hg⟩ := Bits.onto 1
  have hn : g ≠ 0 := fun h => by subst g; rw [Bits.base] at hg; contradiction
  let E := (twisted p).frame
  refine ⟨E.term g 1, E.scalar (roots.c 0), ?_⟩
  intro he
  rw [E.term_scalar,E.scalar_term,one_mul,mul_one,roots.shift,add_zero] at he
  exact roots.distinct hn (dvd_of_eq (E.term_inj g he))
end RingResearch.GD.Model
end


/- Source: GD6/Lower.lean -/
section
namespace RingResearch.GD
open MulOpposite

section
variable {A : Type} [Ring A]

def pairMap (a b : A) : (Aᵐᵒᵖ × Aᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ where
  toFun r := r.1 * op a + r.2 * op b
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,add_mul]; abel
  map_smul' c x := by simp [mul_add,mul_assoc]

/-- A split presentation would have to lift every relation, using the same
first coordinate that recovers the first generator. -/
theorem lift_relation (a b x y : A) (h : a*x = b*y)
    (hp : Module.Projective Aᵐᵒᵖ (LinearMap.range (pairMap a b))) :
    ∃ r s w : A, a*r + b*s = a ∧ r*x = w*y := by
  let F := pairMap a b
  let u : LinearMap.range F := ⟨op a, (1,0), by simp [F,pairMap]⟩
  let v : LinearMap.range F := ⟨op b, (0,1), by simp [F,pairMap]⟩
  have hrel : op x • u = op y • v := by
    apply Subtype.ext
    change op x * op a = op y * op b
    rw [← op_mul,← op_mul,h]
  have hsur : Function.Surjective F.rangeRestrict := by
    rintro ⟨_,z,rfl⟩
    exact ⟨z,rfl⟩
  obtain ⟨g,hg⟩ := Module.projective_lifting_property F.rangeRestrict
    (LinearMap.id : LinearMap.range F →ₗ[Aᵐᵒᵖ] LinearMap.range F) hsur
  have hu : (g u).1 * op a + (g u).2 * op b = op a :=
    congrArg Subtype.val (LinearMap.congr_fun hg u)
  have hr := congrArg g hrel
  rw [map_smul,map_smul] at hr
  have hw : op x * (g u).1 = op y * (g v).1 := congrArg Prod.fst hr
  exact ⟨(g u).1.unop,(g u).2.unop,(g v).1.unop, by
    simpa only [unop_add,unop_mul,unop_op] using congrArg unop hu, by
    simpa only [unop_mul,unop_op] using congrArg unop hw⟩
end

section
variable {G H A : Type} [AddCommGroup G] [Binary G] [CommRing H] [Ring A]
  {α : Action G H} (E : Frame α A) (D : Roots α)

theorem cancel₂ (x y : G) : x + (x+y) = y := by
  rw [← add_assoc,Binary.twice,zero_add]

omit [Binary G] in
theorem coeff_right (g h : G) (b : H) (x : A) :
    E.coeff (g+h) (x * E.term h b) = E.coeff g x * α.act g b * E.C g h := by
  induction x using E.induction with
  | hzero => simp
  | hadd u v hu hv => rw [add_mul, map_add, hu, hv, map_add, add_mul,add_mul]
  | hsingle i z =>
    rw [E.mul]
    by_cases hh : g = i
    · subst i; rw [E.same,E.same]
    · rw [E.other (show g+h ≠ i+h from fun he => hh (add_right_cancel he)),
        E.other hh,zero_mul,zero_mul]

theorem obstruction (r s q : G)
    (hsb : ¬ D.c 0 ∣ E.C s (s+q))
    (hsr : D.c 0 ∣ E.C s (s+r)) (hrs : D.c r ∣ E.C (r+s) (s+q)) :
    ¬ Module.Projective Aᵐᵒᵖ (LinearMap.range (pairMap (E.term r 1) (E.term s 1))) := by
  intro hp
  let X := α.act r (E.C s (s+q))
  let Y := α.act s (E.C r (r+q))
  have hrel : E.term r 1 * E.term (r+q) X = E.term s 1 * E.term (s+q) Y := by
    rw [E.mul,E.mul,cancel₂,cancel₂,one_mul,one_mul]
    unfold X Y
    rw [α.twice,α.twice,mul_comm]
  obtain ⟨l,m,n,hu,hw⟩ := lift_relation _ _ _ _ hrel hp
  have h₁ := congrArg (E.coeff r) hu
  have hleft := E.coeff_mul_term r 0 1 l
  rw [add_zero,E.zero_C,one_mul,mul_one] at hleft
  have hright := E.coeff_mul_term s (s+r) 1 m
  rw [cancel₂,one_mul] at hright
  rw [map_add,hleft,hright,E.same] at h₁
  have hnd : ¬D.c r ∣ E.coeff 0 l := by
    intro hl
    have ht := map_dvd (α.act r) hl
    rw [D.shift,Binary.twice] at ht
    apply (D.prime 0).not_dvd_one
    rw [← h₁]
    exact dvd_add ht (dvd_mul_of_dvd_right hsr _)
  have h₂ := congrArg (E.coeff (r+q)) hw
  have hl := coeff_right E 0 (r+q) X l
  rw [zero_add,α.act_zero,E.C_zero,mul_one] at hl
  have hr := coeff_right E (r+s) (s+q) Y n
  rw [add_assoc r s (s+q),cancel₂] at hr
  rw [hl,hr] at h₂
  have hdx : D.c r ∣ E.coeff 0 l * X := h₂.symm ▸ dvd_mul_of_dvd_right hrs _
  have hx := ((D.prime r).dvd_or_dvd hdx).resolve_left hnd
  apply hsb
  apply (α.dvd_iff r _ _).mp
  rw [D.shift,add_zero]
  exact hx
end

namespace Model
theorem point_onto (p : Chart) (x : Point) : ∃ g : Bits, p.xi g.level = x := by
  obtain ⟨n,rfl⟩ := p.xi.surjective x
  obtain ⟨g,hg⟩ := Bits.onto n
  exact ⟨g, by rw [hg]⟩

theorem not_hereditary (p : Chart) :
    ∃ I : Ideal (RingOf p)ᵐᵒᵖ, ¬Module.Projective (RingOf p)ᵐᵒᵖ I := by
  obtain ⟨r,hr⟩ := point_onto p a
  obtain ⟨s,hs⟩ := point_onto p b
  obtain ⟨q,hq⟩ := point_onto p c
  refine ⟨_,obstruction (twisted p).frame roots r s q ?_ ?_ ?_⟩
  · apply (law p _ _ _).mpr
    simp only [Bits.levels,Bits.base,zero_add,cancel₂,p.from_zero]
    rw [Chart.d,hs,hq]
    decide
  · by_contra hn
    have ht := (law p _ _ _).mp hn
    simp only [Bits.levels,Bits.base,zero_add,cancel₂,p.from_zero] at ht
    rw [Chart.d,hs,hr] at ht
    exact (by decide : dst b a ≠ 0) ht
  · by_contra hn
    have ht := (law p _ _ _).mp hn
    simp only [Bits.levels,cancel₂,Chart.d,hr,hs,hq] at ht
    exact (by decide : dst a b + dst b c ≠ dst a c) ht

end Model
end RingResearch.GD
end


/- Source: GD6/Weights.lean -/
section
namespace RingResearch.GD.Model
open MvPolynomial
noncomputable section
variable (p : Chart)

theorem factor_order (g h z : Bits) :
    ∃ w : H, ¬roots.c z ∣ w ∧
      (twisted p).C g h = roots.c z ^ excess p g h z * w := by
  classical
  let n := power p g h z
  let e := Finsupp.single z n
  let m := power p g h - e
  have he : e ≤ power p g h := Finsupp.single_le_iff.mpr le_rfl
  have hsum : e + m = power p g h := add_tsub_cancel_of_le he
  have hm : m z = 0 := by simp [m,e,n,Finsupp.tsub_apply]
  let w : B := monomial (Bits.carry g h) (monomial m 1)
  refine ⟨inc w, ?_, ?_⟩
  · change ¬ inc (y z) ∣ inc w
    rw [div_inc]
    unfold w
    rw [root_monomial,X_dvd_monomial,hm]
    simp
  · change inc (factor p g h) = inc (y z) ^ n * inc w
    rw [← map_pow,← map_mul]
    apply congrArg inc
    unfold w factor y
    rw [← map_pow,C_mul_monomial,X_pow_eq_monomial,monomial_mul_monomial,one_mul,hsum]

abbrev t := roots.c 0
def scale (x : Bits) := t ^ dist p x 0
def step (x y : Bits) := action.act x ((twisted p).C (x+y) y)

theorem scale_ne (x : Bits) : scale p x ≠ 0 := pow_ne_zero _ (roots.prime 0).ne_zero

theorem step_order (x y : Bits) : ∃ w : H, ¬t ∣ w ∧
    scale p x * step p x y = scale p y * (t ^ dist p x y * w) := by
  obtain ⟨w,hw,he⟩ := factor_order p (x+y) y x
  refine ⟨action.act x w, ?_, ?_⟩
  · intro hd
    apply hw
    apply (action.dvd_iff x _ _).mp
    rw [roots.shift,Binary.twice]
    exact hd
  · have h := excess_add p (x+y) y x
    rw [cancel₂,Binary.twice] at h
    unfold scale step t
    rw [he,map_mul,map_pow,roots.shift,Binary.twice,← mul_assoc,← mul_assoc,
      ← pow_add,← pow_add,add_comm (dist p x 0),h,add_comm (dist p x y)]

def unitPart (x y : Bits) := Classical.choose (step_order p x y)
def W (x y : Bits) := t ^ dist p x y * unitPart p x y
theorem unitPart_good (x y : Bits) : ¬t ∣ unitPart p x y :=
  (Classical.choose_spec (step_order p x y)).1
theorem W_eq (x y : Bits) : scale p x * step p x y = scale p y * W p x y :=
  (Classical.choose_spec (step_order p x y)).2

theorem W_self (x : Bits) : W p x x = 1 := by
  apply mul_left_cancel₀ (scale_ne p x)
  rw [← W_eq,step,Binary.twice,(twisted p).C_zero,map_one]

theorem step_cocycle (x y z : Bits) : step p x y * step p y z =
    action.act x ((twisted p).C (x+y) (y+z)) * step p x z := by
  have h := congrArg (action.act x) ((twisted p).cocycle (x+y) (y+z) z)
  rw [add_assoc x y (y+z), cancel₂,add_assoc y z z,Binary.twice,add_zero,
    map_mul,map_mul,← action.act_add,cancel₂] at h
  exact (mul_comm _ _).trans h.symm

/-- Equation (3) holds already over H. -/
theorem W_cocycle (x y z : Bits) : W p x y * W p y z =
    action.act x ((twisted p).C (x+y) (y+z)) * W p x z := by
  apply mul_left_cancel₀ (scale_ne p z)
  calc
    _ = W p x y * (scale p z * W p y z) := by ring
    _ = (scale p y * W p x y) * step p y z := by rw [← W_eq]; ring
    _ = scale p x * (step p x y * step p y z) := by rw [← W_eq,mul_assoc]
    _ = action.act x ((twisted p).C (x+y) (y+z)) * (scale p x * step p x z) := by
      rw [step_cocycle]; ring
    _ = _ := by rw [W_eq]; ring

end
end RingResearch.GD.Model
end


/- Source: GD6/Projective.lean -/
section
open CategoryTheory

namespace RingResearch.GD
theorem quotient_bound {R : Type} [Ring R] (I : Ideal R) (hn : ¬Module.Projective R I) :
    2 ≤ projectiveDimension (ModuleCat.of R (R ⧸ I)) := by
  let S := ShortComplex.mk (ModuleCat.ofHom I.subtype) (ModuleCat.ofHom I.mkQ) (by
    rw [← ModuleCat.ofHom_comp]
    have hz : I.mkQ.comp I.subtype = 0 := by
      ext x
      exact Submodule.Quotient.mk_eq_zero _ |>.mpr x.property
    rw [hz,ModuleCat.ofHom_zero])
  have hex : Function.Exact I.subtype I.mkQ := by
    rw [LinearMap.exact_iff,Submodule.ker_mkQ,Submodule.range_subtype]
  have hs : S.ShortExact := ModuleCat.shortComplex_shortExact S hex
    (show Function.Injective I.subtype from Subtype.val_injective) I.mkQ_surjective
  have h₂ : Projective S.X₂ := by
    change Projective (ModuleCat.of R R)
    infer_instance
  have h₁ : ¬ Projective S.X₁ := fun h => hn ((IsProjective.iff_projective _).mpr h)
  have hb := mt (hs.hasProjectiveDimensionLT_X₃_iff 0 h₂).mp
    (mt projective_iff_hasProjectiveDimensionLT_one.mpr h₁)
  simpa using (projectiveDimension_ge_iff S.X₃ 2).mpr hb

namespace Model
theorem lower_bound (p : Chart) :
    ∃ I : Ideal (RingOf p)ᵐᵒᵖ,
      2 ≤ projectiveDimension (ModuleCat.of (RingOf p)ᵐᵒᵖ ((RingOf p)ᵐᵒᵖ ⧸ I)) := by
  obtain ⟨I,hn⟩ := not_hereditary p
  exact ⟨I, quotient_bound I hn⟩

end Model
end RingResearch.GD
end


/- Source: GD6/Bridge.lean -/
section
namespace RingResearch.GD.Model
open MulOpposite
noncomputable section
variable (p : Chart)

def pt (x : Bits) := p.xi x.level

def entry (b y : Bits) (x : RingOf p) :=
  W p b y * action.act b ((twisted p).frame.coeff (b+y) x)

theorem entry_finite (b : Bits) (x : RingOf p) :
    {y | entry p b y x ≠ 0}.Finite := by
  obtain ⟨s,hs⟩ := (twisted p).frame.finite x
  apply ((s.finite_toSet).image (fun g => b+g)).subset
  intro y hy
  refine ⟨b+y,?_,cancel₂ _ _⟩
  by_contra hn
  apply hy
  rw [entry,hs _ hn,map_zero,mul_zero]

def rep (b : Bits) : RingOf p →+ (Bits →₀ H) where
  toFun x := Finsupp.onFinset (entry_finite p b x).toFinset (fun y => entry p b y x)
    (fun y hy => (entry_finite p b x).mem_toFinset.mpr hy)
  map_zero' := by
    ext y
    change entry p b y 0 = 0
    rw [entry,map_zero,map_zero,mul_zero]
  map_add' x z := by
    ext y
    change entry p b y (x+z) = entry p b y x + entry p b y z
    rw [entry,entry,entry,map_add,map_add,mul_add]

theorem rep_mem (b : Bits) (x : RingOf p) : rep p b x ∈ row (pt p) t ⟨pt p b,0⟩ := by
  intro y
  change t ^ (0+dist p b y) ∣ entry p b y x
  rw [zero_add,entry,W,mul_assoc]
  exact dvd_mul_right _ _

theorem rep_injective (b : Bits) : Function.Injective (rep p b) := by
  intro x z h
  apply (twisted p).frame.ext
  intro g
  have he : entry p b (b+g) x = entry p b (b+g) z := DFunLike.congr_fun h (b+g)
  rw [entry,entry,cancel₂] at he
  have hw : W p b (b+g) ≠ 0 := mul_ne_zero (pow_ne_zero _ (roots.prime 0).ne_zero)
    (fun hz => unitPart_good p b (b+g) (hz.symm ▸ dvd_zero _))
  exact (action.act b).injective (mul_left_cancel₀ hw he)

/-- Operator identity on arbitrary elements, for left multiplication by a basis element. -/
theorem intertwine (b y : Bits) (x : RingOf p) :
    rep p b ((twisted p).frame.term (b+y) 1 * x) = W p b y • rep p y x := by
  ext z
  change entry p b z _ = W p b y * entry p y z x
  have hc := (twisted p).frame.coeff_mul_term (b+y) (y+z) 1 x
  rw [add_assoc b y (y+z),cancel₂,one_mul] at hc
  rw [entry,entry,hc,map_mul,← action.act_add,cancel₂,← mul_assoc (W p b y),W_cocycle]
  ring_nf; rfl

theorem rep_scalar (b : Bits) (s : H) (x : RingOf p) :
    rep p b ((twisted p).frame.scalar (action.act b s) * x) = s • rep p b x := by
  ext y
  change entry p b y _ = s * entry p b y x
  rw [entry,entry,(twisted p).frame.coeff_scalar,map_mul,action.twice]
  ring

/-- Clearing denominators at the prime t. -/
theorem clear_row (b : Bits) (r : Bits →₀ H) (hr : r ∈ row (pt p) t ⟨pt p b,0⟩) :
    ∃ s : H, ¬t ∣ s ∧ ∃ x : RingOf p, s • r = rep p b x := by
  classical
  induction r using Finsupp.induction with
  | zero => exact ⟨1,(roots.prime 0).not_dvd_one,0,by rw [smul_zero,map_zero]⟩
  | single_add y d f hy _ ih =>
    have hf := Finsupp.notMem_support_iff.mp hy
    have hd := hr y
    rw [Finsupp.add_apply,Finsupp.single_eq_same,hf,add_zero] at hd
    change t ^ (0 + dist p b y) ∣ d at hd
    rw [zero_add] at hd
    obtain ⟨s,hs,z,hz⟩ := ih (by
      intro i
      by_cases h : y = i
      · subst i; rw [hf]; exact dvd_zero _
      · simpa only [Finsupp.add_apply,Finsupp.single_eq_of_ne (Ne.symm h),zero_add] using hr i)
    obtain ⟨a,rfl⟩ := hd
    let w := unitPart p b y
    let X := (twisted p).frame.term (b+y) (action.act b (s*a))
    refine ⟨w*s,fun h => ((roots.prime 0).dvd_or_dvd h).elim (unitPart_good p b y) hs,
      X + (twisted p).frame.scalar (action.act b w) * z,?_⟩
    rw [map_add,rep_scalar,← hz,smul_add,← mul_smul]
    congr 1
    ext i
    change (w*s) * (Finsupp.single y (t ^ dist p b y * a)) i = entry p b i X
    unfold X entry
    by_cases hi : i = y
    · subst i
      rw [Finsupp.single_eq_same,(twisted p).frame.same,action.twice,W]
      unfold w
      ring
    · rw [Finsupp.single_eq_of_ne hi,(twisted p).frame.other
        (show b+i ≠ b+y from fun h => hi (add_left_cancel h)),map_zero,mul_zero,mul_zero]

end
end RingResearch.GD.Model
end


/- Source: GD6/Filtration.lean -/
section
open CategoryTheory

namespace RingResearch.GD
variable {R : Type} [Ring R]

def CyclicBound (I : Ideal R) :=
  HasProjectiveDimensionLT (ModuleCat.of R (R ⧸ I)) 3

theorem cyclic_step (I : Ideal R) (y : R)
    (h₁ : CyclicBound (Submodule.comap (LinearMap.mulRight R y) I))
    (h₃ : CyclicBound (I ⊔ Ideal.span {y})) : CyclicBound I := by
  let K := Submodule.comap (LinearMap.mulRight R y) I
  let J : Ideal R := I ⊔ Ideal.span {y}
  let f := Submodule.mapQ K I (LinearMap.mulRight R y) le_rfl
  let g := Submodule.mapQ I J LinearMap.id (show I ≤ J from le_sup_left)
  have hf (x : R) : f (K.mkQ x) = I.mkQ (x*y) := rfl
  have hg (x : R) : g (I.mkQ x) = J.mkQ x := rfl
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := K.mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero K).mpr ((Submodule.Quotient.mk_eq_zero I).mp hx)
  have hsur : Function.Surjective g := by
    intro x
    obtain ⟨a,rfl⟩ := J.mkQ_surjective x
    exact ⟨I.mkQ a,rfl⟩
  have hz : g.comp f = 0 := by
    apply LinearMap.ext
    intro x
    obtain ⟨a,rfl⟩ := K.mkQ_surjective x
    apply (Submodule.Quotient.mk_eq_zero J).mpr
    exact Submodule.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨a,rfl⟩)
  have hex : Function.Exact f g := by
    intro x
    constructor
    · intro hx
      obtain ⟨a,rfl⟩ := I.mkQ_surjective x
      have ha := (Submodule.Quotient.mk_eq_zero J).mp hx
      obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp ha
      obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton'.mp hw
      have he : I.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hv
      exact ⟨K.mkQ z, by rw [hf,map_add,he,zero_add]⟩
    · rintro ⟨z,rfl⟩
      exact LinearMap.congr_fun hz z
  let S := ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
    (by rw [← ModuleCat.ofHom_comp,hz,ModuleCat.ofHom_zero])
  have hs : S.ShortExact := ModuleCat.shortComplex_shortExact S hex hinj hsur
  exact hs.hasProjectiveDimensionLT_X₂ 3 h₁ h₃

theorem cyclic_all {G H : Type} [AddCommGroup G] [Binary G] [CommRing H] [Nontrivial H]
    [IsDomain R] {α : Action G H} (E : Frame α R) (D : Roots α)
    (h : ∀ b, ∀ I : Above (E.scalar (D.c b)), CyclicBound I.val)
    (I : Ideal R) : CyclicBound I := by
  have hprod (s : List G) : ∀ J : Ideal R, (s.map (E.scalar ∘ D.c)).prod ∈ J → CyclicBound J := by
    induction s with
    | nil =>
      intro J hJ
      simp only [List.map_nil,List.prod_nil] at hJ
      have he : J = ⊤ := (Ideal.eq_top_iff_one J).mpr hJ
      subst J
      unfold CyclicBound
      apply hasProjectiveDimensionLT_of_ge _ 1 3 (by decide)

    | cons b l ih =>
      intro J hJ
      rw [List.map_cons,List.prod_cons] at hJ
      apply cyclic_step J ((l.map (E.scalar ∘ D.c)).prod)
      · exact h b ⟨_,hJ⟩
      · exact ih _ (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
  by_cases hi : I = ⊥
  · subst I
    unfold CyclicBound
    have hp : Module.Projective R (R ⧸ (⊥ : Ideal R)) :=
      Module.Projective.of_equiv (Submodule.quotEquivOfEqBot (⊥ : Ideal R) rfl).symm
    exact hasProjectiveDimensionLT_of_ge _ 1 3 (by decide)
  obtain ⟨x,hx,hm⟩ := E.crossing I hi
  obtain ⟨u,hu,s,hs⟩ := D.factor x hx
  rw [hs,map_mul] at hm
  obtain ⟨v,hv⟩ := (hu.map E.scalar).exists_left_inv
  have hi' := I.mul_mem_left v hm
  rw [← mul_assoc,hv,one_mul,map_list_prod,List.map_map] at hi'
  exact hprod _ _ hi'

end RingResearch.GD
end


/- Source: GD6/Principal.lean -/
section
namespace RingResearch.GD.Model
open MulOpposite
noncomputable section
abbrev Opp (p : Chart) := (RingOf p)ᵐᵒᵖ
abbrev Tag := Bits × ℕ
variable (p : Chart) (b : Bits)

def τ : H →+* Opp p :=
  (twisted p).frame.opposite.scalar.comp (action.act b).toRingHom

theorem τ_unop (s : H) : (τ p b s).unop =
    (twisted p).frame.scalar (action.act b s) := by
  change ((twisted p).frame.opposite.scalar (action.act b s)).unop = _
  rw [Frame.op_scalar,unop_op]

theorem τ_ne {s : H} (hs : s ≠ 0) : τ p b s ≠ 0 := by
  intro h
  apply hs
  apply (action.act b).injective
  apply (twisted p).frame.opposite.scalar_inj
  rw [map_zero,map_zero]
  exact h

theorem base_eq : τ p b t = (twisted p).frame.opposite.scalar (roots.c b) := by
  change (twisted p).frame.opposite.scalar (action.act b (roots.c 0)) = _
  rw [roots.shift,add_zero]

def label (d : Tag) : Shift := ⟨pt p d.1, d.2 + dist p b d.1⟩
def gen (d : Tag) : Opp p :=
  op ((twisted p).frame.term (b+d.1) 1) * τ p b (t ^ d.2)

theorem gen_ne (d : Tag) : gen p b d ≠ 0 := by
  apply mul_ne_zero _ (τ_ne p b (pow_ne_zero _ (roots.prime 0).ne_zero))
  intro h
  have he : (twisted p).frame.term (b+d.1) 1 = 0 := congrArg unop h
  exact one_ne_zero ((twisted p).frame.term_inj _ (he.trans ((twisted p).frame.term_zero _).symm))

theorem gen_base : gen p b (b,1) = τ p b t := by
  simp only [gen,Binary.twice,(twisted p).frame.one,op_one,one_mul,pow_one]

theorem gen_term (g : Bits) : gen p b (b+g,0) = (twisted p).frame.opposite.term g 1 := by
  rw [gen,cancel₂,pow_zero,map_one,mul_one]
  change _ = op ((twisted p).frame.term g (action.act g 1))
  rw [map_one]

theorem slide (d : Tag) (s : H) :
    τ p d.1 s * gen p b d = gen p b d * τ p b s := by
  have h : τ p d.1 s * op ((twisted p).frame.term (b+d.1) 1) =
      op ((twisted p).frame.term (b+d.1) 1) * τ p b s := by
    apply unop_injective
    rw [unop_mul,unop_mul,τ_unop,τ_unop,unop_op,(twisted p).frame.term_scalar,
      (twisted p).frame.scalar_term,one_mul,mul_one,← action.act_add,
      add_assoc,Binary.twice,add_zero]
  rw [gen,← mul_assoc,h,mul_assoc,mul_assoc,← map_mul,← map_mul,mul_comm s]

def vec : Opp p →+ (Bits →₀ H) :=
  (rep p b).comp opAddEquiv.symm.toAddMonoidHom

theorem vec_τ (x : Opp p) (s : H) :
    vec p b (x * τ p b s) = s • vec p b x := by
  change rep p b ((x * τ p b s).unop) = _
  rw [unop_mul,τ_unop,rep_scalar]
  rfl

theorem vec_gen (d : Tag) (x : Opp p) :
    vec p b (x * gen p b d) =
      (t ^ (label p b d).h * unitPart p b d.1) • vec p d.1 x := by
  rw [gen,← mul_assoc,vec_τ]
  change _ • rep p b (_ * x.unop) = _
  rw [unop_op,intertwine,smul_smul,W,← mul_assoc,← pow_add]
  rfl

theorem vec_mem (d : Tag) (x : Opp p) :
    vec p b (x * gen p b d) ∈ row (pt p) t (label p b d) := by
  rw [vec_gen]
  intro i
  have hi := rep_mem p d.1 x.unop i
  change t ^ (0 + dist p d.1 i) ∣ (vec p d.1 x) i at hi
  rw [zero_add] at hi
  change t ^ ((label p b d).h + dist p d.1 i) ∣
    t ^ (label p b d).h * unitPart p b d.1 * (vec p d.1 x) i
  rw [pow_add,mul_assoc]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hi _)

theorem remove_height {ι O : Type} [CommRing O] (π : ι → Point) (t : O)
    (x : Point) (n : ℕ) (r : ι →₀ O) (hr : r ∈ row π t ⟨x,n⟩) :
    ∃ z ∈ row π t ⟨x,0⟩, t^n • z = r := by
  classical
  induction r using Finsupp.induction with
  | zero => exact ⟨0,Submodule.zero_mem _,smul_zero _⟩
  | single_add i a f hi _ ih =>
    have hf := Finsupp.notMem_support_iff.mp hi
    obtain ⟨z,hz,he⟩ := ih (by
      intro j
      by_cases hj : i = j
      · subst j; rw [hf]; exact dvd_zero _
      · simpa only [Finsupp.add_apply,Finsupp.single_eq_of_ne (Ne.symm hj),zero_add] using hr j)
    have ha := hr i
    rw [Finsupp.add_apply,Finsupp.single_eq_same,hf,add_zero] at ha
    change t^(n+dst x (π i)) ∣ a at ha
    rw [pow_add] at ha
    obtain ⟨w,rfl⟩ := ha
    refine ⟨Finsupp.single i (t^dst x (π i) * w) + z,Submodule.add_mem _ ?_ hz,?_⟩
    · apply single_box
      simp only [Shift.exp,zero_add]
      exact dvd_mul_right _ _
    · rw [smul_add,he,Finsupp.smul_single,smul_eq_mul,mul_assoc]

theorem clear_gen (d : Tag) {x : Opp p}
    (hx : vec p b x ∈ row (pt p) t (label p b d)) :
    ∃ s : H, ¬t ∣ s ∧ ∃ y, x * τ p b s = y * gen p b d := by
  obtain ⟨z,hz,he⟩ := remove_height (pt p) t (pt p d.1) (label p b d).h _ hx
  obtain ⟨s,hs,y,hy⟩ := clear_row p d.1 z hz
  refine ⟨s * unitPart p b d.1,
    fun h => ((roots.prime 0).dvd_or_dvd h).elim hs (unitPart_good p b d.1),op y,?_⟩
  have hinj : Function.Injective (vec p b) := (rep_injective p b).comp unop_injective
  apply hinj
  rw [vec_τ,vec_gen,← he,show vec p d.1 (op y) = s • z from hy.symm,
    smul_smul,smul_smul]
  congr 1
  ring

end
end RingResearch.GD.Model
end


/- Source: GD6/Check.lean -/
section
open CategoryTheory

namespace RingResearch.GD.Model
/-- For exactly the same ring, without any row exactness hypotheses. -/
theorem verified (p : Chart) :
    IsDomain (RingOf p) ∧ (∃ x y : RingOf p, x*y ≠ y*x) ∧
    IsNoetherianRing (RingOf p) ∧ IsNoetherianRing (RingOf p)ᵐᵒᵖ ∧
    KrullEq (RingOf p) 2 (RingOf p) ∧ KrullEq (RingOf p)ᵐᵒᵖ 3 (RingOf p)ᵐᵒᵖ ∧
    ∃ I : Ideal (RingOf p)ᵐᵒᵖ,
      2 ≤ projectiveDimension (ModuleCat.of (RingOf p)ᵐᵒᵖ ((RingOf p)ᵐᵒᵖ ⧸ I)) := by
  obtain ⟨hd,hl,hr,kl,kr⟩ := ring_dimensions p
  exact ⟨hd,noncommutative p,hl,hr,kl,kr,lower_bound p⟩

end RingResearch.GD.Model
end


/- Source: GD6/Eliminate.lean -/
section
/-! A finite elimination criterion for projectivity of the relations among
generators of a left ideal. We will use it over the opposite ring. -/
namespace RingResearch.GD.Direct
open Finset
variable {R ι K F M : Type} [Ring R]
  [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F]
  [AddCommGroup M] [Module R M]

/-- Remove coordinate m after clearing a common denominator.
The exceptional factor 1-s factors through the distinguished generator c. -/
def Peel (K : Type) [AddCommGroup K] [Module R K] (a : ι → R) (c : R) : Prop :=
  ∀ (B : Finset ι) (f : ι → K →ₗ[R] R), B.Nontrivial →
    (∀ x, ∑ i ∈ B, f i x * a i = 0) →
    ∃ m ∈ B, ∃ j ∈ B, j ≠ m ∧ ∃ (s u v : R) (l q : ι → R) (g : K →ₗ[R] R),
      (∀ i, l i * a i = a i * s) ∧
      (∀ i, a i - l i * a i = q i * c) ∧
      u * a m = v * a j ∧ (∀ x, f m x * l m = g x * u)

def Lifts (p : M →ₗ[R] F) (T : K → F) : Prop :=
  ∃ h : K →ₗ[R] M, ∀ x, p (h x) = T x

variable {p : M →ₗ[R] F} {φ : F →ₗ[R] R}

theorem Lifts.add {T U : K → F} (h : Lifts p T) (h' : Lifts p U) :
    Lifts p (fun x => T x + U x) := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨r,hr⟩ := h'
  exact ⟨l+r,fun x => by rw [LinearMap.add_apply,map_add,hl,hr]⟩

theorem lift_one (hp : ∀ z, φ z = 0 → ∃ y, p y = z)
    (z : F) (hz : φ z = 0) (g : K →ₗ[R] R) :
    Lifts p (fun x => g x • z) := by
  obtain ⟨y,rfl⟩ := hp z hz
  exact ⟨g.smulRight y,fun x => map_smul p _ _⟩

theorem lift_sum (hp : ∀ z, φ z = 0 → ∃ y, p y = z)
    (B : Finset ι) (z : ι → F) (hz : ∀ i, φ (z i) = 0) (f : ι → K →ₗ[R] R) :
    Lifts p (fun x => ∑ i ∈ B, f i x • z i) := by
  choose y hy using fun i => hp _ (hz i)
  refine ⟨∑ i ∈ B, (f i).smulRight (y i),fun x => ?_⟩
  simp only [LinearMap.sum_apply,LinearMap.smulRight_apply,map_sum,map_smul,hy]

variable [IsDomain R]

theorem lift_all (hp : ∀ z, φ z = 0 → ∃ y, p y = z)
    (U : ι → F) (C : F) (hC : φ C ≠ 0) (ha : ∀ i, φ (U i) ≠ 0)
    (step : Peel K (φ ∘ U) (φ C)) (B : Finset ι) (f : ι → K →ₗ[R] R)
    (hrel : ∀ x, ∑ i ∈ B, f i x * φ (U i) = 0) :
    Lifts p (fun x => ∑ i ∈ B, f i x • U i) := by
  classical
  induction B using Finset.strongInductionOn generalizing f with
  | _ B ih =>
    by_cases hb : B.Nontrivial
    case neg =>
      refine ⟨0,fun x => ?_⟩
      have hs : (B : Set ι).Subsingleton := Set.not_nontrivial_iff.mp hb
      rw [LinearMap.zero_apply,map_zero]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      have he := hrel x
      rw [Finset.sum_eq_single_of_mem i hi
        (fun j hj hn => (hn (hs hj hi)).elim)] at he
      rw [(mul_eq_zero.mp he).resolve_right (ha i),zero_smul]
    obtain ⟨m,hm,j,hj,hne,s,u,v,l,q,g,hl,hq,he,hg⟩ := step B f hb hrel
    simp only [Function.comp_apply] at hl hq he
    let D := B.erase m
    have hj' : j ∈ D := mem_erase.mpr ⟨hne,hj⟩
    let f' (i : ι) := (LinearMap.mulRight R (l i)).comp (f i) +
      if i = j then (LinearMap.mulRight R v).comp g else 0
    have hf' (i : ι) (x : K) : f' i x = f i x * l i + if i = j then g x * v else 0 := by
      unfold f'
      split <;> rfl
    have hq0 (x : K) : ∑ i ∈ B, f i x * q i = 0 := by
      apply mul_right_cancel₀ hC
      rw [Finset.sum_mul,zero_mul]
      simp_rw [mul_assoc,← hq,hl,mul_sub,← mul_assoc]
      rw [Finset.sum_sub_distrib,← Finset.sum_mul,hrel,zero_mul,sub_zero]
    let Z (i : ι) := U i - l i • U i - q i • C
    have hz (i : ι) : φ (Z i) = 0 := by
      simp only [Z,map_sub,map_smul,smul_eq_mul,hq,sub_self]
    let V := u • U m - v • U j
    have hv : φ V = 0 := by simp only [V,map_sub,map_smul,smul_eq_mul,he,sub_self]
    have heq (x : K) :
        ∑ i ∈ B, f i x • U i =
        (∑ i ∈ B, f i x • Z i) + g x • V + ∑ i ∈ D, f' i x • U i := by
      have hD : ∑ i ∈ D, f' i x • U i =
          (∑ i ∈ D, (f i x * l i) • U i) + (g x * v) • U j := by
        simp only [hf',add_smul,Finset.sum_add_distrib]
        apply congrArg ((∑ i ∈ D, (f i x * l i) • U i) + ·)
        rw [Finset.sum_eq_single_of_mem j hj' (fun i _ hij => by
          rw [ite_eq_right hij,zero_smul]),ite_eq_left rfl]
      have hZ : ∑ i ∈ B, f i x • Z i =
          (∑ i ∈ B, f i x • U i) - ∑ i ∈ B, (f i x * l i) • U i := by
        simp only [Z,smul_sub,← mul_smul,Finset.sum_sub_distrib]
        rw [← Finset.sum_smul,hq0,zero_smul,sub_zero]
      rw [hZ,hD,← Finset.add_sum_erase B (fun i => (f i x * l i) • U i) hm,hg]
      unfold V D
      rw [smul_sub,← mul_smul,← mul_smul]
      abel
    have hr' (x : K) : ∑ i ∈ D, f' i x * φ (U i) = 0 := by
      have h := congrArg φ (heq x)
      simpa only [map_sum,map_add,map_smul,smul_eq_mul,hz,hv,mul_zero,
        Finset.sum_const_zero,hrel,zero_add] using h.symm
    simp_rw [heq]
    exact ((lift_sum hp B Z hz f).add (lift_one hp V hv g)).add
      (ih D (Finset.erase_ssubset hm) f' hr')

end RingResearch.GD.Direct
end


/- Source: GD6/Denominator.lean -/
section
namespace RingResearch.GD
open MulOpposite

theorem factor_lin {R K : Type} [Ring R] [IsDomain R] [AddCommGroup K] [Module R K]
    {d : R} (hd : d ≠ 0) (f : K →ₗ[R] R) (hf : ∀ x, ∃ z, f x = z*d) :
    ∃ g : K →ₗ[R] R, ∀ x, f x = g x * d := by
  choose g hg using hf
  refine ⟨{toFun := g, map_add' := ?_,map_smul' := ?_},hg⟩
  · intro x y
    apply mul_right_cancel₀ hd
    rw [add_mul,← hg,← hg,← hg,map_add]
  · intro a x
    apply mul_right_cancel₀ hd
    change g (a • x) * d = a * g x * d
    rw [mul_assoc,← hg,← hg,map_smul,smul_eq_mul]

namespace Model
noncomputable section
variable (p : Chart) (b : Bits)

theorem good_mul {s r : H} (hs : ¬t ∣ s) (hr : ¬t ∣ r) : ¬t ∣ s*r :=
  fun h => ((roots.prime 0).dvd_or_dvd h).elim hs hr

theorem stabilize (d : Tag) (x y : Opp p) (s : H) (h : x = y * gen p b d) :
    x * τ p b s = (y * τ p d.1 s) * gen p b d := by
  rw [h,mul_assoc,mul_assoc,slide]

theorem clear_map (d : Tag) {K : Type} [AddCommGroup K] [Module (Opp p) K]
    [Module.Finite (Opp p) K] (f : K →ₗ[Opp p] Opp p)
    (h : ∀ x, vec p b (f x) ∈ row (pt p) t (label p b d)) :
    ∃ s : H, ¬t ∣ s ∧ ∃ g : K →ₗ[Opp p] Opp p, ∀ x, f x * τ p b s = g x * gen p b d := by
  classical
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := Opp p) (M := K)
  choose r hr y hy using fun i => clear_gen p b d (h (v i))
  let s := ∏ i : Fin n, r i
  have hs : ¬t ∣ s := prime_no_prod (roots.prime 0) r Finset.univ (fun i _ => hr i)
  let L := (LinearMap.mulRight (Opp p) (τ p b s)).comp f
  let N := LinearMap.range (LinearMap.mulRight (Opp p) (gen p b d))
  have ht : ⊤ ≤ Submodule.comap L N := by
    rw [← hv]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨w,hw⟩ := (Finset.dvd_prod_of_mem r (Finset.mem_univ i) : r i ∣ s)
    change f (v i) * τ p b s ∈ N
    rw [show s = r i * w from hw,map_mul,← mul_assoc]
    exact ⟨_,(stabilize p b d _ (y i) w (hy i)).symm⟩
  refine ⟨s,hs,?_⟩
  apply factor_lin (gen_ne p b d) L
  intro x
  have hx : L x ∈ N := ht (show x ∈ (⊤ : Submodule (Opp p) K) from trivial)
  obtain ⟨z,hz⟩ := hx
  exact ⟨z,hz.symm⟩

/-- Normalize the scalar used to clear denominators modulo the base prime. -/
theorem normalize (s : H) (hs : ¬t ∣ s) :
    ∃ w : H, t ∣ 1 - s*w := by
  obtain ⟨w,hw⟩ := roots.residue 0 s hs
  exact ⟨w,by rw [mul_comm s]; exact hw⟩

theorem adjust (d : Tag) {s : H} (hs : t ∣ 1 - s) :
    ∃ q : Opp p, gen p b d - τ p d.1 s * gen p b d = q * τ p b t := by
  obtain ⟨w,hw⟩ := hs
  refine ⟨gen p b d * τ p b w,?_⟩
  rw [slide,mul_assoc,← map_mul,mul_comm w,← hw,map_sub,map_one,mul_sub,mul_one]

end
end Model
end RingResearch.GD
end


/- Source: GD6/Reduction.lean -/
section
open CategoryTheory
universe v
namespace RingResearch.GD

theorem baer_bound {R : Type} [Ring R] (h : ∀ I : Ideal R, CyclicBound I)
    (X : ModuleCat.{v} R) : projectiveDimension X ≤ 2 := by
  suffices HasProjectiveDimensionLT X 3 by
    simpa using (projectiveDimension_le_iff X 2).mpr this
  apply hasProjectiveDimensionLT_of_enoughInjectives X 3
  intro Y
  have hi : HasInjectiveDimensionLT Y 3 := by
    apply ModuleCat.hasInjectiveDimensionLT_of_quotients
    intro I
    let U := ModuleCat.of R (R ⧸ I)
    let V := ModuleCat.of R (Shrink.{v} (R ⧸ I))
    have hp : HasProjectiveDimensionLE U 2 := h I
    have hp' : HasProjectiveDimensionLT V 3 :=
      ModuleCat.hasProjectiveDimensionLE_of_linearEquiv (M := U) (N := V)
        (Shrink.linearEquiv R _).symm 2
    exact HasProjectiveDimensionLT.subsingleton V 3 3 le_rfl Y
  exact HasInjectiveDimensionLT.subsingleton Y 3 3 le_rfl X

namespace Model
/-- The requested upper bound is equivalent to this restricted family. -/
def LocalBound (p : Chart) :=
  ∀ b : Bits, ∀ I : Above ((twisted p).frame.opposite.scalar (roots.c b)), CyclicBound I.val

theorem upper_of_local (p : Chart) (h : LocalBound p) (X : ModuleCat.{v} (RingOf p)ᵐᵒᵖ) :
    projectiveDimension X ≤ 2 :=
  baer_bound (cyclic_all (twisted p).frame.opposite roots h) X

noncomputable def rightGlobal (p : Chart) :=
  ⨆ X : ModuleCat.{0} (RingOf p)ᵐᵒᵖ, projectiveDimension X

theorem global_lower (p : Chart) : 2 ≤ rightGlobal p := by
  obtain ⟨I,hi⟩ := lower_bound p
  exact hi.trans (le_iSup projectiveDimension (ModuleCat.of (RingOf p)ᵐᵒᵖ ((RingOf p)ᵐᵒᵖ ⧸ I)))

theorem global_eq_iff (p : Chart) : rightGlobal p = 2 ↔ LocalBound p := by
  refine ⟨fun hg b I => ?_, fun h =>
    le_antisymm (iSup_le (upper_of_local p h)) (global_lower p)⟩
  let X := ModuleCat.of (RingOf p)ᵐᵒᵖ ((RingOf p)ᵐᵒᵖ ⧸ I.val)
  have h : projectiveDimension X ≤ rightGlobal p := le_iSup projectiveDimension X
  rw [hg] at h
  exact (projectiveDimension_le_iff X 2).mp (by simpa using h)

end Model
end RingResearch.GD
end


/- Source: GD6/Criterion.lean -/
section
open CategoryTheory
namespace RingResearch.GD.Direct
variable {R ι F : Type} [Ring R] [AddCommGroup F] [Module R F]

theorem dim_of_ker [Module.Projective R F] (φ : F →ₗ[R] R)
    (hk : Module.Projective R (LinearMap.ker φ)) : CyclicBound (LinearMap.range φ) := by
  let I := LinearMap.range φ
  have surj : Function.Surjective φ.rangeRestrict := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  have hp : Module.Projective R (LinearMap.ker φ.rangeRestrict) := by
    rw [LinearMap.ker_rangeRestrict]
    exact hk
  have hs := LinearMap.shortExact_shortComplexKer surj
  have hK : Projective (ModuleCat.of R (LinearMap.ker φ.rangeRestrict)) :=
    (IsProjective.iff_projective _).mp hp
  have hF : Projective (ModuleCat.of R F) := inferInstance
  have hI : HasProjectiveDimensionLT (ModuleCat.of R I) 2 :=
    (hs.hasProjectiveDimensionLT_X₃_iff 0 hF).mpr
      (projective_iff_hasProjectiveDimensionLT_one.mp hK)
  let S := ShortComplex.mk (ModuleCat.ofHom I.subtype) (ModuleCat.ofHom I.mkQ) (by
    rw [← ModuleCat.ofHom_comp]
    have hz : I.mkQ.comp I.subtype = 0 := by
      ext x
      exact (Submodule.Quotient.mk_eq_zero I).mpr x.property
    rw [hz,ModuleCat.ofHom_zero])
  have hex : Function.Exact I.subtype I.mkQ := by
    rw [LinearMap.exact_iff,Submodule.ker_mkQ,Submodule.range_subtype]
  have hq : S.ShortExact := ModuleCat.shortComplex_shortExact S hex
    (show Function.Injective I.subtype from Subtype.val_injective) I.mkQ_surjective
  have hR : Projective (ModuleCat.of R R) := inferInstance
  exact (hq.hasProjectiveDimensionLT_X₃_iff 1 hR).mpr hI

variable [Fintype ι]

noncomputable def present (a : ι → R) : (ι → R) →ₗ[R] R :=
  ∑ i, (LinearMap.proj i : (ι → R) →ₗ[R] R).smulRight (a i)

theorem present_apply (a : ι → R) (v : ι → R) :
    present a v = ∑ i, v i * a i := by
  rw [present,LinearMap.sum_apply]
  rfl

theorem present_unit [DecidableEq ι] (a : ι → R) (j : ι) :
    present a (Pi.single j 1) = a j := by
  rw [present_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun i _ hn => by
    rw [Pi.single_eq_of_ne hn,zero_mul]),Pi.single_eq_same,one_mul]

theorem present_range (a : ι → R) :
    LinearMap.range (present a) = Submodule.span R (Set.range a) := by
  classical
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    rw [present_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (v i)
      (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,present_unit a i⟩

variable [IsDomain R]

theorem projective_kernel (a : ι → R) (ha : ∀ i, a i ≠ 0) (c : R) (hc : c ≠ 0)
    (hc' : c ∈ LinearMap.range (present a))
    (hstep : Peel (LinearMap.ker (present a)) a c) :
    Module.Projective R (LinearMap.ker (present a)) := by
  classical
  let φ := present a
  let K := LinearMap.ker φ
  let π := Finsupp.linearCombination R (id : K → K)
  have hπ : Function.Surjective π := Finsupp.linearCombination_surjective R Function.surjective_id
  let p := K.subtype.comp π
  have hp : ∀ z, φ z = 0 → ∃ y, p y = z := by
    intro z hz
    obtain ⟨y,hy⟩ := hπ ⟨z,hz⟩
    exact ⟨y,congrArg Subtype.val hy⟩
  let U (i : ι) : ι → R := Pi.single i 1
  have hu : φ ∘ U = a := funext (present_unit a)
  let f (i : ι) : K →ₗ[R] R := (LinearMap.proj i).comp K.subtype
  obtain ⟨C,hC⟩ := hc'
  have hg : Peel K (φ ∘ U) (φ C) := by rw [hu,show φ C = c from hC]; exact hstep
  have hrel (x : K) : ∑ i, f i x * φ (U i) = 0 := by
    simp only [show ∀ i, φ (U i) = a i from present_unit a]
    exact (present_apply a x.val).symm.trans x.property
  obtain ⟨l,hl⟩ := lift_all hp U C (by exact hC.symm ▸ hc)
    (fun i => by rw [show φ (U i) = a i from present_unit a i]; exact ha i)
    hg Finset.univ f hrel
  apply Module.Projective.of_split l π
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  refine (hl x).trans ?_
  change ∑ i, x.val i • (Pi.single i (1:R) : ι → R) = x.val
  simp_rw [← Pi.single_smul,smul_eq_mul,mul_one]
  funext i
  rw [Finset.sum_apply]
  exact Fintype.sum_pi_single i x.val

variable [IsNoetherianRing R]

theorem criterion (I : Ideal R) (a : ι → R)
    (hspan : Submodule.span R (Set.range a) = I) (ha : ∀ i, a i ≠ 0)
    (c : R) (hc : c ≠ 0) (hmem : c ∈ I)
    (h : ∀ (K : Type) [AddCommGroup K] [Module R K] [Module.Finite R K], Peel K a c) :
    CyclicBound I := by
  have he := (present_range a).trans hspan
  have hfin : Module.Finite R (LinearMap.ker (present a)) := by infer_instance
  rw [← he]
  exact dim_of_ker _ (projective_kernel a ha c hc (by rw [he]; exact hmem) (h _))

end RingResearch.GD.Direct
end


/- Source: GD6/Common.lean -/
section
namespace RingResearch.GD.Model
open MulOpposite
noncomputable section
variable (p : Chart) (b : Bits)

theorem label_meet (i j : Tag) :
    ∃ d, label p b d = (label p b i).meet (label p b j) := by
  let a := label p b i
  let z := a.meet (label p b j)
  obtain ⟨y,hy⟩ := point_onto p z.x
  have hz : pt p y = z.x := hy
  have h₁ : a.x ≤ z.x :=
    (le_iff _ _).mpr ⟨le_rfl,le_max_left _ _⟩
  have h₂ : dist p b y ≤ z.h := by
    change dst (pt p b) (pt p y) ≤ i.2 + dst (pt p b) a.x
    rw [hz]
    have h := dst_triangle (pt p b) a.x z.x
    rw [(dst_zero _ _).mpr h₁,add_zero] at h
    omega
  refine ⟨(y,z.h - dist p b y),?_⟩
  change Shift.mk (pt p y) (z.h - dist p b y + dist p b y) = z
  rw [hz,Nat.sub_add_cancel h₂]

theorem common_multiple (i j d : Tag)
    (he : row (pt p) t (label p b d) =
      row (pt p) t (label p b i) ⊓ row (pt p) t (label p b j)) :
    ∃ r : H, ¬t ∣ r ∧ ∃ u v, gen p b d * τ p b r = u * gen p b i ∧
      gen p b d * τ p b r = v * gen p b j := by
  have hd := vec_mem p b d 1
  rw [one_mul,he] at hd
  obtain ⟨s,hs,u,hu⟩ := clear_gen p b i hd.1
  obtain ⟨w,hw,v,hv⟩ := clear_gen p b j hd.2
  refine ⟨s*w,good_mul hs hw,u * τ p i.1 w,v * τ p j.1 s,?_,?_⟩
  · rw [map_mul,← mul_assoc]
    exact stabilize p b i _ _ _ hu
  · rw [mul_comm s w,map_mul,← mul_assoc]
    exact stabilize p b j _ _ _ hv

variable {K : Type} [AddCommGroup K] [Module (Opp p) K] [Module.Finite (Opp p) K]

/-- One scalar works simultaneously for all values of f. It can be chosen
congruent to 1 modulo t. The corrected factorization is a linear map. -/
theorem common_correction (i j d : Tag) (f : K →ₗ[Opp p] Opp p)
    (he : row (pt p) t (label p b d) =
      row (pt p) t (label p b i) ⊓ row (pt p) t (label p b j))
    (hf : ∀ x, vec p b (f x * gen p b i) ∈ row (pt p) t (label p b d)) :
    ∃ s : H, t ∣ 1-s ∧ ∃ (u v : Opp p) (g : K →ₗ[Opp p] Opp p),
      u * gen p b i = v * gen p b j ∧ ∀ x, f x * τ p i.1 s = g x * u := by
  obtain ⟨r,hr,u,v,hu,hv⟩ := common_multiple p b i j d he
  obtain ⟨s,hs,g,hg⟩ := clear_map p b d ((LinearMap.mulRight (Opp p) (gen p b i)).comp f) hf
  obtain ⟨w,hw⟩ := normalize (s*r) (good_mul hs hr)
  refine ⟨s*r*w,hw,u * τ p i.1 w,v * τ p j.1 w,g,?_,?_⟩
  · rw [← stabilize p b i _ _ _ hu,← stabilize p b j _ _ _ hv]
  · intro x
    have hx : (f x * gen p b i) * τ p b s = g x * gen p b d := hg x
    apply mul_right_cancel₀ (gen_ne p b i)
    calc
      _ = (f x * gen p b i) * τ p b (s*r*w) := by rw [mul_assoc (f x),slide,mul_assoc (f x)]
      _ = (g x * gen p b d) * τ p b r * τ p b w := by
        rw [map_mul,map_mul,← mul_assoc,← mul_assoc,hx]
      _ = _ := by rw [mul_assoc (g x),hu]; simp only [mul_assoc,slide]

end
end RingResearch.GD.Model
end


/- Source: GD6/Peel.lean -/
section
namespace RingResearch.GD.Model
open MulOpposite Finset
variable (p : Chart) (b : Bits)

noncomputable section
local instance : AddCommGroup H := (inferInstance : CommRing H).toAddCommGroup
theorem peel_family {ι : Type} (d : ι → Tag) (K : Type)
    [AddCommGroup K] [Module (Opp p) K] [Module.Finite (Opp p) K] :
    Direct.Peel K (fun i => gen p b (d i)) (τ p b t) := by
  classical
  intro B f hb hrel
  let a := fun i => label p b (d i)
  obtain ⟨z,hz,hmax⟩ := last_shift (B.image a) (hb.nonempty.image a)
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hz
  let D := B.erase m
  have hd : D.Nonempty := by
    obtain ⟨i,hi,j,hj,hij⟩ := hb
    by_cases h : i = m
    · exact ⟨j,mem_erase.mpr ⟨h ▸ Ne.symm hij,hj⟩⟩
    · exact ⟨i,mem_erase.mpr ⟨h,hi⟩⟩
  let S := a '' (↑D : Set ι)
  have hne : S.Nonempty := Set.Nonempty.image a hd
  have hbefore : ∀ w ∈ S, w.before (a m) := by
    rintro _ ⟨i,hi,rfl⟩
    exact hmax _ (Finset.mem_image.mpr ⟨i,mem_of_mem_erase hi,rfl⟩)
  obtain ⟨w,hw,he⟩ := row_meet_sum (pt p) t S hne hbefore
  obtain ⟨j,hj,rfl⟩ := hw
  obtain ⟨e,he'⟩ := label_meet p b (d m) (d j)
  change label p b e = (a m).meet (a j) at he'
  have hmeet : row (pt p) t (label p b e) =
      row (pt p) t (a m) ⊓ row (pt p) t (a j) := by
    rw [he',row_meet _ _ (hbefore (a j) ⟨j,hj,rfl⟩)]
  have hrow (x : K) : vec p b (f m x * gen p b (d m)) ∈ row (pt p) t (label p b e) := by
    rw [he',← he]
    refine ⟨vec_mem p b _ _,?_⟩
    have ht := hrel x
    rw [← Finset.add_sum_erase _ _ hm] at ht
    rw [eq_neg_of_add_eq_zero_left ht,map_neg,map_sum]
    apply Submodule.neg_mem
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : a i ∈ S := ⟨i,hi,rfl⟩
    have hle : row (pt p) t (a i) ≤ ⨆ w ∈ S, row (pt p) t w :=
      le_iSup_of_le (a i) (le_iSup_of_le hi' le_rfl)
    exact hle (vec_mem p b _ _)
  obtain ⟨s,hs,u,v,g,hu,hg⟩ := common_correction p b (d m) (d j) e (f m) hmeet hrow
  choose q hq using fun i => adjust p b (d i) hs
  have hjs := Finset.mem_erase.mp (show j ∈ B.erase m from hj)
  exact ⟨m,hm,j,hjs.2,hjs.1,τ p b s,u,v,(fun i => τ p (d i).1 s),q,g,
    (fun i => slide p b (d i) s),hq,hu,hg⟩

end
end RingResearch.GD.Model
end


/- Source: GD6/Upper.lean -/
section
open CategoryTheory
universe v
namespace RingResearch.GD.Model
variable (p : Chart)

theorem homogeneous (b : Bits)
    (I : Above ((twisted p).frame.opposite.scalar (roots.c b))) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → Tag),
      Submodule.span (Opp p) (Set.range (fun i => gen p b (d i))) = I.val := by
  classical
  let E := (twisted p).frame.opposite
  let S : Set (Opp p) := {x | x ∈ I.val ∧ ∃ d, gen p b d = x}
  let J := Submodule.span (Opp p) S
  have hc : E.scalar (roots.c b) ∈ J :=
    Submodule.subset_span ⟨I.property,(b,1),(gen_base p b).trans (base_eq p b)⟩
  have he : J = I.val := by
    refine le_antisymm (Submodule.span_le.mpr fun _ h => h.1) ?_
    intro x hx
    apply (E.mem_iff roots b ⟨J,hc⟩ x).mpr
    intro g hg
    have hu := (E.mem_iff roots b I x).mp hx g hg
    exact Submodule.subset_span (s := S) ⟨hu,(b+g,0),gen_term p b g⟩
  have hno : IsNoetherianRing (Opp p) := (ring_dimensions p).2.2.1
  obtain ⟨B,hB,hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S (R := Opp p)).mp
    (IsNoetherian.noetherian J)
  choose d hd using fun i : B => (hB i.property).2
  have heq : Set.range (fun i : B => gen p b (d i)) = (↑B : Set (Opp p)) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      change gen p b (d i) ∈ (↑B : Set (Opp p))
      rw [hd]
      exact i.property
    · intro h
      exact ⟨⟨x,h⟩,hd _⟩
  exact ⟨B,inferInstance,d,by rw [heq,← hspan]; exact he⟩

/-- All cyclic quotients killed on their generator by one coefficient prime. -/
theorem local_bound : LocalBound p := by
  intro b I
  obtain ⟨ι,hι,d,hd⟩ := homogeneous p b I
  have hno : IsNoetherianRing (Opp p) := (ring_dimensions p).2.2.1
  have hc : τ p b t ∈ I.val := by rw [base_eq]; exact I.property
  exact Direct.criterion I.val _ hd (fun i => gen_ne p b (d i)) (τ p b t)
    (τ_ne p b (roots.prime 0).ne_zero) hc (fun K _ _ _ => peel_family p b d K)

theorem right_upper (X : ModuleCat.{v} (RingOf p)ᵐᵒᵖ) :
    projectiveDimension X ≤ 2 := upper_of_local p (local_bound p) X

theorem right_global_two : rightGlobal p = 2 :=
  (global_eq_iff p).mpr (local_bound p)

end RingResearch.GD.Model
end


/- Source: GD6/Result.lean -/
section
open CategoryTheory
namespace RingResearch.GD
open _root_.RingResearch.GD.Model

/-- The right regular module has Krull dimension three and fails the bound two.
All right modules have projective dimension at most two and a cyclic one attains it. -/
theorem counterexample :
    ∃ (A : Type) (_ : Ring A), IsDomain A ∧ (∃ x y : A, x*y ≠ y*x) ∧
      IsNoetherianRing A ∧ IsNoetherianRing Aᵐᵒᵖ ∧
      KrullEq A 2 A ∧ KrullEq Aᵐᵒᵖ 3 Aᵐᵒᵖ ∧ ¬KrullLE Aᵐᵒᵖ 2 Aᵐᵒᵖ ∧
      (⨆ X : ModuleCat.{0} Aᵐᵒᵖ, projectiveDimension X) = 2 ∧
      (∀ X : ModuleCat.{0} Aᵐᵒᵖ, projectiveDimension X ≤ 2) ∧
      ∃ I : Ideal Aᵐᵒᵖ, projectiveDimension (ModuleCat.of Aᵐᵒᵖ (Aᵐᵒᵖ ⧸ I)) = 2 := by
  obtain ⟨p⟩ := exists_chart
  obtain ⟨hd,hn,hl,hr,kl,kr,I,hi⟩ := verified p
  have hlt : (2 : Ord) < 3 := by
    have h := Order.lt_succ (2 : Ord)
    rw [Order.succ_eq_add_one] at h
    exact h
  exact ⟨RingOf p,inferInstance,hd,hn,hl,hr,kl,kr,kr.2.2 2 hlt,
    right_global_two p, right_upper p, I,le_antisymm (right_upper p _) hi⟩

#print axioms Direct.lift_all
#print axioms Direct.projective_kernel
#print axioms clear_gen
#print axioms clear_map
#print axioms counterexample
end RingResearch.GD
end
