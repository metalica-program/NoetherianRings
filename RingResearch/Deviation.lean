module

public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Hom.Basic

@[expose] public section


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
