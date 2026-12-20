module

public import RingResearch.ACVerticalField

@[expose] public section


/-!
# The vertical derivation has precisely the old constants
-/

noncomputable section
namespace RingResearch.Infinite
def Slot.column : Slot → ℕ
  | .time => 0
  | .jet _ l => l

namespace Space
variable {F : Type} [Field F] (p : Space Var F)

theorem v_kills_partials {n : ℕ} {f} (hf : f ∈ p.K (n+1)) (e : p.vert n f = 0)
    (r l : ℕ) : p.partialD (n,.jet r l) f = 0 := by
  let A (k : ℕ) : Set Var := {v | v.2.column < k}
  have ma : Monotone A := fun _ _ h _ hv => lt_of_lt_of_le hv h
  obtain ⟨b,hb⟩ := p.bounded A ma (fun i _ => ⟨i.2.column+1,Nat.lt_succ_self _⟩) (p.total f)
  have init : p.partialD (n,.jet r (max l b)) f = 0 :=
    p.erase (by change ¬ max l b < b; omega) hb
  have aux (j) (le : j ≤ max l b) : p.partialD (n,.jet r j) f = 0 := by
    induction le using Nat.decreasingInduction with
    | self => exact init
    | of_succ j _ ih =>
      have h := p.vcomm n r j hf
      rw [e,ih,map_zero,map_zero,sub_zero] at h
      exact h.symm
  exact aux l (le_max_left _ _)

theorem v_restrict [CharZero F] {n : ℕ} {f} (hf : f ∈ p.K (n+1)) (e : p.vert n f = 0) :
    f ∈ p.S n 1 := by
  apply p.restrict hf
  rintro ⟨m,z⟩ h ne
  change m < n+1 at h
  change ¬(m < n ∨ m = n ∧ z.weight < 1) at ne
  have eq : m = n := by omega
  subst m
  cases z with
  | time => exact (ne (Or.inr ⟨rfl,Nat.zero_lt_one⟩)).elim
  | jet r l => exact p.v_kills_partials hf e r l

theorem time_only {n f} (hf : f ∈ p.S n 1) :
    p.vert n f = p.partialD (n,.time) f := by
  apply p.agree (p.vl n) (p.pd _) _ hf
  rintro ⟨m,v⟩ (h|⟨he,hv⟩)
  · have e : m ≠ n := (show m < n from h).ne
    rw [vert,p.block_other e,p.other (by simp [Ne.symm e] : (n,Slot.time) ≠ (m,v))]
  · change m = n at he
    subst m
    cases v with
    | time => rw [p.same]; exact p.vt n
    | jet r l => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hv)).elim

theorem v_constants [CharZero F] {n : ℕ} {f} (hf : f ∈ p.K (n+1)) (e : p.vert n f = 0) :
    f ∈ p.K n := by
  have hs := p.v_restrict hf e
  rw [p.time_only hs] at e
  have h := (p.p_constants n 0).only f hs (fun _ => e)
  rwa [p.s0] at h

end Space
end RingResearch.Infinite
