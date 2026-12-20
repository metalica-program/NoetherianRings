module

public import RingResearch.UpperSets
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sets

@[expose] public section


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
