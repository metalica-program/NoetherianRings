module

public import RingResearch.ACSupport

@[expose] public section


/-!
# Infinitely many blocks of jet variables

In the formal proof both indices of G are zero-based. Thus G n r l
denotes the variable g^(n)_(r+1,l) in the paper.
-/

noncomputable section
namespace RingResearch.Infinite

inductive Slot
  | time
  | jet (r l : ℕ)
  deriving DecidableEq

abbrev Var := ℕ × Slot

def Slot.weight : Slot → ℕ
  | time => 0
  | jet r _ => r+1

def before (n : ℕ) : Set Var := {i | i.1 < n}
def row (n : ℕ) : Set Var := {i | i.1 = n}
def strip (n k : ℕ) : Set Var := {i | i.1 < n ∨ i.1 = n ∧ i.2.weight < k}

def source : ℕ → ℕ → Slot
  | 0, _ => .time
  | k+1, l => .jet k l

def target : ℕ → ℕ → Slot
  | 0, _ => .jet 0 0
  | k+1, l => .jet (k+1) l

theorem source_weight (k l) : (source k l).weight = k := by cases k <;> rfl

theorem target_weight (k l) : (target k l).weight = k+1 := by cases k <;> rfl

theorem strip_step (n) : Monotone (strip n) := by
  rintro _ _ h x (e|⟨e,a⟩)
  · exact Or.inl e
  · exact Or.inr ⟨e,a.trans_le h⟩

theorem strip_next {n k : ℕ} {i : Var} (hi : i ∈ strip n (k+1)) (he : i ∉ strip n k) :
    ∃ l, i = (n,source k l) := by
  rcases i with ⟨m,v⟩
  have h : m = n ∧ v.weight = k := by
    simp only [strip,Set.mem_ofPred_eq] at hi he; omega
  obtain ⟨rfl,rfl⟩ := h
  cases v with
  | time => exact ⟨0,rfl⟩
  | jet _ l => exact ⟨l,rfl⟩

namespace Space
variable {F : Type} [Field F] (p : Space Var F)

def t (n : ℕ) := p.X (n,.time)
def G (n r l : ℕ) := p.X (n,.jet r l)
def K (n : ℕ) := p.pool (before n)
def W (n : ℕ) := p.pool (row n)
def S (n k : ℕ) := p.pool (strip n k)

theorem km : Monotone p.K := fun _ _ h => p.sub (fun _ he => lt_of_lt_of_le he h)
theorem sm (n) : Monotone (p.S n) := fun _ _ h => p.sub (strip_step n h)

theorem s0 (n) : p.S n 0 = p.K n := by
  unfold S K
  congr 1
  ext i; simp [strip,before]

theorem ks (n k) : p.K n ≤ p.S n k := p.sub (fun _ h => Or.inl h)

theorem sk (n k) : p.S n k ≤ p.K (n+1) := by
  apply p.sub
  intro i hi
  simp only [strip,before,Set.mem_ofPred_eq] at *
  omega

theorem wk (n) : p.W n ≤ p.K (n+1) :=
  p.sub (fun _ h => lt_of_eq_of_lt h (Nat.lt_succ_self _))

theorem inW (n v) : p.X (n,v) ∈ p.W n := p.var (show (n,v) ∈ row n from rfl)

theorem inK (n v) : p.X (n,v) ∈ p.K (n+1) := p.wk n (p.inW n v)

theorem tm (n) : p.t n ∈ p.K (n+1) := p.inK n _
theorem gw (n r l) : p.G n r l ∈ p.W n := p.inW n _
theorem gm (n r l) : p.G n r l ∈ p.K (n+1) := p.inK n _

theorem ts (n) {k} (h : 0 < k) : p.t n ∈ p.S n k :=
  p.var (show (n,Slot.time) ∈ strip n k from Or.inr ⟨rfl,h⟩)

theorem gs (n r l) {k} (h : r+1 < k) : p.G n r l ∈ p.S n k :=
  p.var (show (n,Slot.jet r l) ∈ strip n k from Or.inr ⟨rfl,h⟩)

theorem s_all (n) {f} (hf : f ∈ p.K (n+1)) : ∃ k, f ∈ p.S n k := by
  refine p.bounded (strip n) (strip_step n) ?_ hf
  intro i hi
  exact ⟨i.2.weight+1,by
    simp only [strip,before,Set.mem_ofPred_eq] at hi ⊢
    omega⟩

theorem mixed (n) {s} (lo : before n ⊆ s) (hi : s ⊆ before (n+1)) :
    Mixed (p.K n) (p.W n) (p.pool s) := by
  refine ⟨p.sub lo,p.pool_le ?_⟩
  intro i h
  apply Subfield.subset_closure
  by_cases he : i.1 < n
  · exact Or.inl (p.var (show i ∈ before n from he))
  · have hl : i.1 < n+1 := hi h
    exact Or.inr ⟨p.var (show i ∈ row n from by change i.1 = n; omega),p.var h⟩

theorem mixed_S (n k) : Mixed (p.K n) (p.W n) (p.S n k) := by
  apply p.mixed _ (fun _ h => Or.inl h)
  intro i hi
  simp only [strip,before,Set.mem_ofPred_eq] at hi ⊢
  omega

theorem mixed_K (n) : Mixed (p.K n) (p.W n) (p.K (n+1)) :=
  p.mixed _ (fun _ h => lt_trans h (Nat.lt_succ_self _)) le_rfl

end Space
end RingResearch.Infinite
