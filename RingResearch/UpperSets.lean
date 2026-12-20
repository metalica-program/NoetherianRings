module

public import RingResearch.Deviation
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section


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
