module

public import RingResearch.Cyclic

@[expose] public section


/-!
# Deviation of increasing sequences

For a poset satisfying ACC, passing to increasing sequences raises
the deviation by at most one. This applies also at limit ordinals.
-/

noncomputable section
namespace RingResearch.Infinite
open Set Filter Order

variable {X : Type} [PartialOrder X] [WellFoundedGT X]

theorem stops (f : ℕ →o X) : ∃ n, ∀ k, n ≤ k → f n = f k :=
  wellFoundedGT_iff_monotone_chain_condition.mp inferInstance f

def endval (f : ℕ →o X) : X := f (stops f).choose

theorem endval_at (f : ℕ →o X) {k : ℕ} (hk : (stops f).choose ≤ k) :
    endval f = f k := (stops f).choose_spec k hk

theorem endval_mono : Monotone (endval (X := X)) := by
  intro f g h
  set n := max (stops f).choose (stops g).choose
  rw [endval_at f (le_max_left _ (stops g).choose),
    endval_at g (le_max_right (stops f).choose _)]
  exact h n

def splitFlag (f g : ℕ →o X) (n : ℕ)
    (h : (stops f).choose ≤ n) (k : (stops g).choose ≤ n) :
    Icc f g ↪o (Fin n → X) × (ℕ →o Icc (endval f) (endval g)) := by
  let t (u : Icc f g) (i : ℕ) : Icc (endval f) (endval g) :=
    ⟨u.val (n+i), (endval_at f (h.trans (Nat.le_add_right _ _))).le.trans (u.property.1 _),
      (u.property.2 _).trans (endval_at g (k.trans (Nat.le_add_right _ _))).ge⟩
  let q (u : Icc f g) : ℕ →o Icc (endval f) (endval g) :=
    ⟨t u,fun _ _ le => u.val.monotone (Nat.add_le_add_left le n)⟩
  refine OrderEmbedding.ofMapLEIff (fun u => (fun i => u.val i.val,q u)) ?_
  intro u v
  constructor
  · intro e i
    by_cases lt : i < n
    · exact e.1 ⟨i,lt⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
      exact e.2 j
  · intro e
    exact ⟨fun i => e i.val,fun j => e (n+j)⟩

theorem flag_dev {X : Type} [PartialOrder X] [WellFoundedGT X] {a : Ord} (h : Dev a X) :
    Dev (succ a) (ℕ →o X) := by
  apply dev_iff.mpr
  intro f hf
  apply (dev_iff.mp h (fun i => endval (f i)) (endval_mono.comp_antitone hf)).mono
  intro i hi
  rw [below_succ_iff]
  let n := max (stops (f (i+1))).choose (stops (f i)).choose
  apply Dev.pull _ (splitFlag (f (i+1)) (f i) n (le_max_left _ _) (le_max_right _ _))
  refine (Dev.pi (Y := fun _ : Fin n => X) (fun _ => h)).prod ?_
  rcases hi with hs|⟨b,ba,hb⟩
  · have : Subsingleton (ℕ →o Icc (endval (f (i+1))) (endval (f i))) :=
      ⟨fun _ _ => OrderHom.ext _ _ (funext fun _ => hs.elim _ _)⟩
    exact dev_subsingleton _ _
  · exact (flag_dev hb).mono (succ_le_of_lt ba)
termination_by a

end RingResearch.Infinite
