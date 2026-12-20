module

public import RingResearch.ACJetField

@[expose] public section


/-!
# The vertical derivation in a block
-/

noncomputable section
namespace RingResearch.Infinite.Space

variable {F : Type} [Field F] (p : Space Var F)

def blockD (n : ℕ) (v : Slot → F) : F →+ F :=
  p.make (fun i => if i.1 = n then v i.2 else 0)

theorem block_rule (n v z) : p.blockD n v (p.X (n,z)) = v z := by
  rw [blockD,p.rule,ite_eq_left rfl]

theorem block_other {m n : ℕ} (e : m ≠ n) (v z) :
    p.blockD n v (p.X (m,z)) = 0 := by
  rw [blockD,p.rule,ite_eq_right e]

theorem block_stay {n v} (h : ∀ z, v z ∈ p.W n)
    {f} (hf : f ∈ p.W n) : p.blockD n v f ∈ p.W n := by
  refine p.into (p.leib _) le_rfl ?_ hf
  rintro ⟨m,z⟩ he
  obtain rfl : m = n := he
  rw [p.block_rule]
  exact h _

def shift (n : ℕ) : Slot → F
  | .time => 1
  | .jet r l => p.G n r (l+1)

def vert (n : ℕ) := p.blockD n (p.shift n)

theorem vl (n) : Leib (p.vert n) := p.leib _

theorem vt (n) : p.vert n (p.t n) = 1 := p.block_rule n (p.shift n) .time

theorem vg (n r l) : p.vert n (p.G n r l) = p.G n r (l+1) :=
  p.block_rule n (p.shift n) (.jet r l)

theorem vs {n k f} (hf : f ∈ p.S n k) : p.vert n f ∈ p.S n k := by
  refine p.into (p.vl _) le_rfl ?_ hf
  rintro ⟨m,z⟩ hm
  rcases hm with h | ⟨e,l⟩
  · have e : m ≠ n := (show m < n from h).ne
    rw [vert,p.block_other e]; exact (p.S _ _).zero_mem
  change m = n at e
  subst m
  cases z with
  | time =>
    rw [show p.X (n,Slot.time) = p.t n from rfl,p.vt]
    exact (p.S _ _).one_mem
  | jet r l' =>
    change p.vert n (p.G n r l') ∈ p.S n k
    rw [p.vg]
    exact p.gs _ _ _ l

theorem vw {n f} (hf : f ∈ p.W n) : p.vert n f ∈ p.W n :=
  p.block_stay (fun z => by
    cases z with
    | time => exact (p.W n).one_mem
    | jet _ _ => exact p.gw n _ _) hf

theorem v_old {n f} (hf : f ∈ p.K n) : p.vert n f = 0 := by
  refine p.kill (p.vl _) ?_ hf
  rintro ⟨m,z⟩ h
  exact p.block_other (show m < n from h).ne _ _

theorem vcomm (n r l : ℕ) {f} (hf : f ∈ p.K (n+1)) :
    p.partialD (n,.jet r (l+1)) (p.vert n f) -
    p.vert n (p.partialD (n,.jet r (l+1)) f) = p.partialD (n,.jet r l) f := by
  let a := (n,Slot.jet r (l+1))
  let b := (n,Slot.jet r l)
  refine p.agree ((p.pd a).comm (p.vl n)) (p.pd b) ?_ hf
  rintro ⟨m,z⟩ _
  change p.partialD a (p.vert n (p.X (m,z))) - p.vert n (p.partialD a (p.X (m,z))) =
    p.partialD b (p.X (m,z))
  have h : p.vert n (p.partialD a (p.X (m,z))) = 0 := by
    by_cases e : a = (m,z)
    · rw [← e,p.same,(p.vl n).one]
    · rw [p.other e,map_zero]
  rw [h,sub_zero]
  by_cases e : m = n
  · subst m
    cases z with
    | time =>
      change p.partialD a (p.vert n (p.t n)) = _
      rw [p.vt,(p.pd a).one,p.other (by simp [b] : b ≠ (n,Slot.time))]
    | jet i j =>
      change p.partialD a (p.vert n (p.G n i j)) = _
      rw [p.vg]
      unfold a b G
      by_cases ij : r = i ∧ l = j
      · obtain ⟨rfl,rfl⟩ := ij
        rw [p.same,p.same]
      · rw [p.other (by simp [ij] : (n,Slot.jet r (l+1)) ≠ (n,Slot.jet i (j+1))),
          p.other (by simp [ij] : (n,Slot.jet r l) ≠ (n,Slot.jet i j))]
  · rw [vert,p.block_other e,map_zero,p.other (by simp [b,Ne.symm e] : b ≠ (m,z))]

end RingResearch.Infinite.Space
