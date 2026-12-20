module

public import RingResearch.ACConstants

@[expose] public section


/-!
# The horizontal motion of the jets
-/

noncomputable section
namespace RingResearch.Infinite.Space
variable {F : Type} [Field F] (p : Space Var F)

def nextJet (n r : ℕ) : ℕ → F
  | 0 => p.G n (r+1) 0
  | l+1 => p.vert n (nextJet n r l) - p.G n 0 1 * p.G n r (l+1)

def drift (n : ℕ) : Slot → F
  | .time => p.G n 0 0
  | .jet r l => p.nextJet n r l

def delta (n) := p.blockD n (p.drift n)

theorem dl (n) : Leib (p.delta n) := p.leib _

theorem dt (n) : p.delta n (p.t n) = p.G n 0 0 := p.block_rule n (p.drift n) .time

theorem dg (n r l) : p.delta n (p.G n r l) = p.nextJet n r l :=
  p.block_rule n (p.drift n) (.jet r l)

theorem dg0 (n r) : p.delta n (p.G n r 0) = p.G n (r+1) 0 := p.dg n r 0

theorem next_w (n r l) : p.nextJet n r l ∈ p.W n := by
  induction l with
  | zero => exact p.gw n _ _
  | succ l ih =>
    exact (p.W n).sub_mem (p.vw ih) ((p.W n).mul_mem (p.gw n _ _) (p.gw n _ _))

theorem dw {n f} (hf : f ∈ p.W n) : p.delta n f ∈ p.W n :=
  p.block_stay (fun z => by
    cases z with
    | time => exact p.gw n _ _
    | jet _ _ => exact p.next_w n _ _) hf

theorem lower (n r l) : p.nextJet n r l - p.G n (r+1) l ∈ p.S n (r+2) := by
  induction l with
  | zero => rw [nextJet,sub_self]; exact (p.S n _).zero_mem
  | succ l ih =>
    have h := p.vs ih
    rw [map_sub,p.vg] at h
    rw [nextJet,sub_right_comm]
    exact (p.S n _).sub_mem h ((p.S n _).mul_mem
      (p.gs n 0 1 (by omega)) (p.gs n r (l+1) (by omega)))

theorem delta_v (n) (f) : p.delta n (p.vert n f) - p.vert n (p.delta n f) =
    -(p.G n 0 1) * p.vert n f := by
  refine p.ext ((p.dl n).comm (p.vl n)) ((p.vl n).scale (-(p.G n 0 1))) ?_ f
  rintro ⟨m,z⟩
  change p.delta n (p.vert n (p.X (m,z))) - p.vert n (p.delta n (p.X (m,z))) =
    -(p.G n 0 1) * p.vert n (p.X (m,z))
  by_cases he : m = n
  · subst m
    cases z with
    | time =>
      change p.delta n (p.vert n (p.t n)) - p.vert n (p.delta n (p.t n)) =
        -(p.G n 0 1) * p.vert n (p.t n)
      rw [p.vt,p.dt,p.vg,(p.dl n).one,zero_sub,mul_one]
    | jet r l =>
      change p.delta n (p.vert n (p.G n r l)) - p.vert n (p.delta n (p.G n r l)) =
        -(p.G n 0 1) * p.vert n (p.G n r l)
      rw [p.vg,p.dg,p.dg,nextJet]; ring
  · rw [vert,delta,p.block_other he,p.block_other he,map_zero,map_zero,sub_zero,mul_zero]

end RingResearch.Infinite.Space
