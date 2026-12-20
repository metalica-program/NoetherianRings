module

public import RingResearch.Distance

@[expose] public section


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

namespace Listing

variable (p : Listing X)

def leftMap (n : ℕ) :
    Closed (p.LeftEdge n) ↪o Set (Fin n) × Ups ℕ × Ups ℕ :=
  Closed.splitMap (Equiv.refl ℕ) n (fun _ => 0) (fun _ => Nat.zero_le _)
    (fun _ _ ha _ he => p.left_tail ha he)

noncomputable def rightMap (n : ℕ) :
    Closed (p.RightEdge n) ↪o Set (Fin n) × Ups X × Ups X :=
  Closed.splitMap p.xi n (p.err n) (p.err_le n) (fun _ _ ha hc he => p.right_color ha hc he)

theorem left_bound (n : ℕ) :
    WellFoundedGT (Closed (p.LeftEdge n)) ∧ Dev 1 (Closed (p.LeftEdge n)) := by
  have : WellFoundedGT (Ups ℕ) := Ups.acc
  exact ⟨(p.leftMap n).wellFoundedGT,
    ((dev_of_wf _).prod (ups_nat.1.prod ups_nat.1)).pull (p.leftMap n)⟩

theorem right_bound (n : ℕ) (ha : WellFoundedGT (Ups X)) (hd : Dev a (Ups X)) :
    WellFoundedGT (Closed (p.RightEdge n)) ∧ Dev a (Closed (p.RightEdge n)) :=
  ⟨(p.rightMap n).wellFoundedGT, ((dev_of_wf _).prod (hd.prod hd)).pull (p.rightMap n)⟩

theorem left_exact : ExactDev 1 (Closed (p.LeftEdge 0)) :=
  ups_nat.transfer
    (Closed.toUps (Equiv.refl ℕ) fun _ _ => p.left_zero)
    (Closed.ofUps (Equiv.refl ℕ) fun _ _ => p.left_zero)

theorem right_exact (hd : ExactDev a (Ups X)) : ExactDev a (Closed (p.RightEdge 0)) :=
  hd.transfer (Closed.toUps p.xi fun _ _ => p.right_zero)
    (Closed.ofUps p.xi fun _ _ => p.right_zero)

end Listing

def Pattern (a : Ord) : Prop :=
  ∃ (X : Type) (_ : PartialOrder X) (p : Listing X),
    (∀ n, WellFoundedGT (Closed (p.LeftEdge n)) ∧ Dev 1 (Closed (p.LeftEdge n))) ∧
    (∀ n, WellFoundedGT (Closed (p.RightEdge n)) ∧ Dev a (Closed (p.RightEdge n))) ∧
    ExactDev 1 (Closed (p.LeftEdge 0)) ∧ ExactDev a (Closed (p.RightEdge 0))

theorem pattern_two : Pattern 2 := by
  obtain ⟨p⟩ := Listing.grid2
  have hd : ExactDev 2 (Ups (Grid 2)) := by simpa using Grid.dimension 2
  exact ⟨_,_,p,p.left_bound,fun n => p.right_bound n (Grid.acc 2) hd.1,
    p.left_exact,p.right_exact hd⟩

theorem pattern_omega : Pattern Ordinal.omega0 := by
  obtain ⟨p⟩ := Listing.layers
  exact ⟨_,_,p,p.left_bound,fun n => p.right_bound n Layers.acc Layers.dimension.1,
    p.left_exact,p.right_exact Layers.dimension⟩

end RingResearch
