# Noetherian domains in Lean 4

Formal proofs accompanying four papers by Riki Kase. The links in the middle column open the published versions on Hexagon. The links on the right open the corresponding Lean statements.

| Paper | Hexagon | Main theorem |
| --- | --- | --- |
| 1 | [Unequal left and right Krull dimensions of Noetherian domains](https://hexagonmath.org/2612.03346v1) | [RingResearch.paperOne](Supplement.lean#L249) |
| 2 | [A Noetherian domain with an infinite descending chain of completely prime ideals](https://hexagonmath.org/2612.03754v2) | [RingResearch.paperTwo](Supplement.lean#L400) |
| 3 | [A maximal ideal of infinite height in a Noetherian domain with the descending chain condition on prime ideals](https://hexagonmath.org/2612.04308v1) | [RingResearch.paperThree](Supplement.lean#L1370) |
| 4 | [A Noetherian domain of global dimension two and right Krull dimension three](https://hexagonmath.org/2612.04428v1) | [RingResearch.GD.counterexample](GD6Single.lean#L3737) |

## Reproduce the proofs

Install [Elan](https://github.com/leanprover/elan). The project uses Lean 4.36.0 and [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

~~~sh
git clone https://github.com/metalica-program/NoetherianRings.git
cd NoetherianRings
lake update
lake exe cache get
lake build Supplement GD6Single
~~~

For papers 1–3, build only `Supplement`. For paper 4, build only `GD6Single`. To see the axiom reports again after building, run `lake env lean Supplement.lean` or `lake env lean GD6Single.lean`.

## Scope

Right modules are represented as left modules over the opposite ring. The first three results share the modules in [RingResearch](RingResearch/). [Supplement.lean](Supplement.lean) extends the formalizations described in the original manuscripts.

1. The same domain realizes left and right module Krull dimensions 2 and δ + 1, with classical Krull dimension 1, for each positive integer δ and for δ = ω.
2. The construction includes a rational algebra structure, finite bounds for proper cyclic quotients on both sides and a quotient isomorphic to the rationals at the start of the descending chain.
3. The domain has one maximal ideal of infinite height. All other prime ideals have finite height, and descending chains of prime ideals stabilize.
4. The domain has left Krull dimension 2, right Krull dimension 3 and right global dimension 2. The theorem includes a cyclic witness without specifying the number of generators of its defining ideal.

The theorem statements specify what is verified. Some proofs differ from the arguments in the papers. The formalizations do not cover every remark or historical claim. See the papers for the use of AI in developing these results.
