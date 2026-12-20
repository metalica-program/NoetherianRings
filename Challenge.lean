module

public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.SetTheory.Ordinal.Arithmetic

@[expose] public section

/-!
# Statements of four results on Noetherian domains

The simple module and ideal conditions use left modules over the ring
or its opposite ring. Module Krull dimension is stated using successive
quotients of descending chains of submodules.
-/

namespace RingResearch
open Set Filter

abbrev Ord := Ordinal.{0}

section
variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]

abbrev Section (U L : Submodule R M) := U ⧸ L.comap U.subtype
end

def KrullLE (R : Type) [Ring R] (a : Ord) (M : Type)
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ f : ℕ → Submodule R M, Antitone f →
    ∀ᶠ i in atTop, Subsingleton (Section (f i) (f (i+1))) ∨
      ∃ b : Iio a, KrullLE R b.val (Section (f i) (f (i+1)))
termination_by a
decreasing_by exact b.property

def KrullEq (R : Type) [Ring R] (a : Ord) (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  KrullLE R a M ∧ Nontrivial M ∧ ∀ b, b < a → ¬KrullLE R b M

namespace Height

def Ordinary {T : Type} [Ring T] (J : Ideal T) : Prop :=
  J.IsTwoSided ∧ J ≠ ⊤ ∧ ∀ x y : T, (∀ t : T, x * t * y ∈ J) → x ∈ J ∨ y ∈ J

def Tall {R : Type} [Ring R] (P : Ideal R) : Prop :=
  ∀ n : ℕ, ∃ Q : Fin (n+1) → Ideal R,
    StrictMono Q ∧ Q 0 = ⊥ ∧ ∀ i, (Q i).IsTwoSided ∧ (Q i).IsPrime ∧ Q i < P

variable {R : Type} [Ring R]

def FiniteHeight (J : Ideal R) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, ∀ f : Fin (n+1) → Ideal R,
    StrictMono f → (∀ i, Ordinary (f i)) → (∀ i, f i ≤ J) → n ≤ N

def PrimeDCC (R : Type) [Ring R] : Prop :=
  ∀ f : ℕ → Ideal R, StrictAnti f → (∀ i, Ordinary (f i)) → False

def HeightOne (J : Ideal R) : Prop :=
  Ordinary (⊥ : Ideal R) ∧ Ordinary J ∧ ⊥ < J ∧ ∀ I < J, Ordinary I → I = ⊥

end Height

open Height MulOpposite
universe u v

def ClassicalOne (A : Type) [Ring A] : Prop :=
  Ordinary (⊥ : Ideal A) ∧ (∃ J : Ideal A, Ordinary J ∧ ⊥ < J) ∧
    ∀ I J : Ideal A, Ordinary I → J.IsTwoSided → ⊥ < I → I < J → J = ⊤

def FullPair (d : Ord) : Prop :=
  ∃ (A : Type) (_ : Ring A), IsDomain A ∧ IsNoetherianRing A ∧ IsNoetherianRing Aᵐᵒᵖ ∧
    KrullEq A 2 A ∧ KrullEq Aᵐᵒᵖ (d+1) Aᵐᵒᵖ ∧ ClassicalOne A

namespace Infinite

def ProperFinite (R : Type) [Ring R] : Prop :=
  ∀ I : Ideal R, I ≠ ⊥ → ∃ n : ℕ, KrullLE R (n : Ord) (R ⧸ I)
open MulOpposite Set

end Infinite

theorem paperOne (d : Ord) (h : (∃ n : ℕ, 0 < n ∧ d = n) ∨ d = Ordinal.omega0) : FullPair d := by
  sorry

theorem paperTwo :
    ∃ (R : Type) (_ : Ring R), Nonempty (Algebra ℚ R) ∧ Infinite.ProperFinite R ∧ Infinite.ProperFinite Rᵐᵒᵖ ∧ IsDomain R ∧ IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ ∧
      KrullEq R Ordinal.omega0 R ∧ KrullEq Rᵐᵒᵖ Ordinal.omega0 Rᵐᵒᵖ ∧
      (∀ J : Ideal R, J.IsTwoSided → J ≠ ⊤ → J.IsPrime) ∧
      (∀ I J : Ideal R, I.IsTwoSided → J.IsTwoSided → I * J = I ⊓ J) ∧
      (∀ J : Ideal R, J.IsTwoSided → J ≠ ⊥ →
        ∃ Q : Ideal R, Q.IsTwoSided ∧ Q.IsPrime ∧ ⊥ < Q ∧ Q < J) ∧
      (∀ (M : Type u) [AddCommGroup M] [Module R M] [IsSimpleModule R M],
        ¬ FaithfulSMul R M) ∧
      (∀ (N : Type v) [AddCommGroup N] [Module Rᵐᵒᵖ N] [IsSimpleModule Rᵐᵒᵖ N],
        ¬ FaithfulSMul Rᵐᵒᵖ N) ∧
      ∃ P : ℕ → Ideal R,
        (∀ n, (P n).IsTwoSided ∧ (P n).IsPrime ∧ P n ≠ ⊥) ∧ StrictAnti P ∧
        (∃ _h : (P 0).IsTwoSided, Nonempty ((R ⧸ P 0) ≃+* ℚ)) ∧
        (∀ x, (∀ n, x ∈ P n) → x = 0) ∧
        (∀ J : Ideal R, J.IsTwoSided → J ≠ ⊥ → J ≠ ⊤ → ∃! n, J = P n) ∧
        (∀ n, ∃ (M : Type) (_ : AddCommGroup M) (_ : Module R M),
          IsSimpleModule R M ∧ Module.annihilator R M = P n) ∧
        (∀ n, ∃ (N : Type) (_ : AddCommGroup N) (_ : Module Rᵐᵒᵖ N),
          IsSimpleModule Rᵐᵒᵖ N ∧ ∀ x : R, op x ∈ Module.annihilator Rᵐᵒᵖ N ↔ x ∈ P n) := by
  sorry

theorem paperThree :
    ∃ (k : Type) (_ : Field k) (_ : CharZero k) (R : Type) (_ : Ring R) (_ : Algebra k R),
    IsDomain R ∧ IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ ∧
    ∃ (P : Ideal R) (φ : R →ₐ[k] k), Function.Surjective φ ∧ RingHom.ker φ = P ∧
      Ordinary P ∧ P.IsMaximal ∧ Tall P ∧ ¬ FiniteHeight P ∧
      (∀ Q : Ideal R, Ordinary Q → Q ≠ P → FiniteHeight Q) ∧
      (∀ Q : Ideal R, Ordinary Q → Q.IsPrime) ∧ PrimeDCC R ∧
      (∀ Q : Ideal R, Ordinary Q → Q ≠ ⊥ → ∃ I ≤ Q, HeightOne I) ∧
      ∀ a : Ord, a < Ordinal.omega0 → ¬ KrullLE R a R ∧ ¬ KrullLE Rᵐᵒᵖ a Rᵐᵒᵖ := by
  sorry

end RingResearch

namespace RingResearch.GD
open CategoryTheory

theorem counterexample :
    ∃ (A : Type) (_ : Ring A), IsDomain A ∧ (∃ x y : A, x*y ≠ y*x) ∧
      IsNoetherianRing A ∧ IsNoetherianRing Aᵐᵒᵖ ∧
      KrullEq A 2 A ∧ KrullEq Aᵐᵒᵖ 3 Aᵐᵒᵖ ∧ ¬KrullLE Aᵐᵒᵖ 2 Aᵐᵒᵖ ∧
      (⨆ X : ModuleCat.{0} Aᵐᵒᵖ, projectiveDimension X) = 2 ∧
      (∀ X : ModuleCat.{0} Aᵐᵒᵖ, projectiveDimension X ≤ 2) ∧
      ∃ I : Ideal Aᵐᵒᵖ, projectiveDimension (ModuleCat.of Aᵐᵒᵖ (Aᵐᵒᵖ ⧸ I)) = 2 := by
  sorry

end RingResearch.GD
