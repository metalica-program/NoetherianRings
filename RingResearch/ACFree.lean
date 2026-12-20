module

public import RingResearch.ACFractions
public import Mathlib.Algebra.MvPolynomial.Derivation

@[expose] public section


/-!
# A field with free variables and all assigned derivations
-/

noncomputable section
namespace RingResearch.Infinite

structure Space (I F : Type) [Field F] where
  X : I → F
  full : ∀ z, z ∈ Subfield.closure (Set.range X)
  make : (I → F) → F →+ F
  leib : ∀ v, Leib (make v)
  rule : ∀ v i, make v (X i) = v i

namespace Space
open MvPolynomial

variable (I : Type)

abbrev Poly := MvPolynomial I ℚ
abbrev RatFun := FractionRing (Poly I)

def embed : Poly I →+* RatFun I := algebraMap _ _

def raw (v : I → RatFun I) : OnRing (Poly I) (RatFun I) where
  d := MvPolynomial.mkDerivation ℚ v
  sum := (MvPolynomial.mkDerivation ℚ v).map_add
  product a b := by
    rw [Derivation.leibniz,Algebra.smul_def,Algebra.smul_def,add_comm,
      mul_comm _ ((MvPolynomial.mkDerivation ℚ v) a)]

theorem poly_mem (p : Poly I) : embed I p ∈ Subfield.closure (Set.range
    (fun i : I => embed I (MvPolynomial.X i))) := by
  let K := Subfield.closure (Set.range (fun i : I => embed I (MvPolynomial.X i)))
  change embed I p ∈ K
  induction p using MvPolynomial.induction_on with
  | C a =>
    have he : embed I (C a) = algebraMap ℚ (RatFun I) a := by
      rw [IsScalarTower.algebraMap_apply ℚ (Poly I) (RatFun I),MvPolynomial.algebraMap_eq]
      rfl
    rw [he]
    simp
  | add x y hx hy => rw [map_add]; exact K.add_mem hx hy
  | mul_X x i hx =>
    rw [map_mul]
    exact K.mul_mem hx (Subfield.subset_closure (Set.mem_range_self i))

def standard : Space I (RatFun I) where
  X i := embed I (MvPolynomial.X i)
  full z := by
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (Poly I) z
    exact (Subfield.closure _).div_mem (poly_mem I a) (poly_mem I b)
  make v := (raw I v).lift
  leib v := (raw I v).leib
  rule v i := by
    rw [embed,OnRing.apply]
    exact MvPolynomial.mkDerivation_X ℚ v i

end Space
end RingResearch.Infinite
