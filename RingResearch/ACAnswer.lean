module

public import RingResearch.ACDirection

@[expose] public section


/-!
# Problem 4(a),(c) — a two-sided Noetherian domain

There is a strictly descending sequence of nonzero two-sided primes,
with zero intersection and cofinal downwards among all nonzero two-sided
ideals. In particular no nonzero prime is minimal among nonzero primes.

All the scalar hypotheses of Fields.result are discharged here.
-/

noncomputable section
namespace RingResearch.Infinite

namespace Space
variable {F : Type} [Field F] [CharZero F] (p : Space Var F)

def fields : Fields F where
  K := p.K
  W := p.W
  Xd := p.D
  t := p.t
  h := p.h
  delta n := p.delta n
  jet := p.jets
  leib := p.deriv
  tm := p.tm
  hm := p.hm
  kill n _ hf := p.D_kill n hf
  coord := p.D_coord
  deriv := p.D_stay
  law _ _ h := p.law h
  nz _ _ := p.nonzero
  test _ _ := p.test
  jet_vert n i := (p.D_vert n (p.gw n 0 (i+1))).trans (p.vg _ _ _)
  jet_low n k f hf := by
    rw [p.D_at n (p.sk n k hf)]; exact p.vs hf
  extra _ _ h _ hf := p.D_extra h hf
  detect i n h k _ hf l := p.row_detect (p.deriv i) (p.D_stay i n)
    (p.D_stay i n _ (p.hm n)) (fun _ e => p.D_extra h e) k hf l
  origin n := p.gw n 0 1
  stable _ _ hf := p.dw hf
  pure_level := p.mixed_S
  pure_total := p.mixed_K
  constants n := by
    refine ⟨fun _ _ hf => p.D_stay n _ _ hf,fun _ => (p.deriv n).one,?_⟩
    intro f hf h
    exact p.v_constants hf ((p.D_at n hf).symm.trans (h 0))

end Space

abbrev Coeff := Space.RatFun Var
abbrev Ambient := (AddMonoid.End Coeff)ᵐᵒᵖ

local instance coeffZero : CharZero Coeff where
  cast_injective := by
    intro a b e
    apply Nat.cast_injective (R := ℚ)
    apply (algebraMap ℚ Coeff).injective
    rwa [map_natCast,map_natCast]

local instance opNontrivial : Nontrivial Ambient :=
  ⟨0,1,fun h => zero_ne_one (α := Coeff)
    (congrArg (fun a : Ambient => a.unop 1) h)⟩

def system : Fields (Space.RatFun Var) := (Space.standard Var).fields

def exampleTower := system.family.tower

/-- A single unconditional witness for both negative answers. -/
theorem answer : Example := system.result

end RingResearch.Infinite
