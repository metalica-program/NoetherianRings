module

public import RingResearch.NHBlocks
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section


/-!
# Noetherianity of the block localization

Once a nonzero polynomial f belongs to an ideal, all nonzero polynomials q
in blocks beyond f can be cancelled in membership tests. Indeed q+f*Y is
invertible for a fresh variable Y. Passing to the fraction field of the tail
then reduces the ascending chain condition to finitely many variables.
-/

noncomputable section
namespace RingResearch.Height.Nagata
open MvPolynomial

abbrev Early (d : ℕ) := {i : Idx // i.1 < d}
abbrev Late (d : ℕ) := {i : Idx // d ≤ i.1}

instance (d : ℕ) : Finite (Early d) := by
  let f : Early d → Fin d × Fin d := fun i =>
    (⟨i.val.1,i.property⟩,⟨i.val.2.val,lt_trans i.val.2.isLt i.property⟩)
  apply Finite.of_injective f
  rintro ⟨⟨i,j⟩,hi⟩ ⟨⟨m,n⟩,hm⟩ h
  have h₁ : i = m := congrArg (fun p => p.1.val) h
  subst m
  have h₂ : j = n := Fin.ext (congrArg (fun p => p.2.val) h)
  subst n
  rfl

abbrev U (d : ℕ) (k : Type) [Field k] := MvPolynomial (Late d) k
abbrev W (d : ℕ) (k : Type) [Field k] := MvPolynomial (Early d) (U d k)
abbrev D (d : ℕ) (k : Type) [Field k] := MvPolynomial (Early d) (FractionRing (U d k))

variable {k : Type} [Field k] {d : ℕ}

def tailMap : U d k →ₐ[k] B k := rename Subtype.val
def join : W d k →+* B k := eval₂Hom tailMap.toRingHom (fun i : Early d => X i.val)

theorem join_c (q : U d k) : join (C q) = tailMap q := eval₂Hom_C _ _ _

theorem join_onto (d : ℕ) (p : B k) : ∃ t : W d k, join t = p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C (C a),by rw [join_c]; exact rename_C _ _⟩
  | add p q hp hq =>
    obtain ⟨s,rfl⟩ := hp
    obtain ⟨t,rfl⟩ := hq
    exact ⟨s+t,map_add _ _ _⟩
  | mul_X p i hp =>
    obtain ⟨s,rfl⟩ := hp
    by_cases h : i.1 < d
    · exact ⟨s * X ⟨i,h⟩,by rw [map_mul,join,eval₂Hom_X']⟩
    · refine ⟨s * C (X (⟨i,le_of_not_gt h⟩ : Late d)),?_⟩
      rw [map_mul,join_c,tailMap,rename_X]

theorem drop_tail (q : U d k) (n : ℕ) (hn : n < d) :
    drop n n (tailMap q) = tailMap q := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [tailMap,rename_C,drop_c]
  | add q s hq hs => rw [map_add,map_add,hq,hs]
  | mul_X q i hq =>
    rw [map_mul,map_mul,hq,tailMap,rename_X,drop_x]
    have ne : ¬ (i.val.1 = n ∧ i.val.2.val < n) := fun h =>
      hn.not_ge (h.1 ▸ i.property)
    rw [ite_eq_right ne]

theorem cancel_tail {f : B k} (hf : f ≠ 0) (fd : ∀ n ≥ d, drop n n f = f)
    (I : Ideal (H k)) (fi : inc f ∈ I) (q : U d k) (hq : q ≠ 0)
    {x : H k} (hx : inc (tailMap q) * x ∈ I) : x ∈ I := by
  have nq : tailMap q ≠ 0 := fun h => hq (MvPolynomial.rename_injective _
    Subtype.val_injective (h.trans (map_zero tailMap).symm))
  obtain ⟨t,ht⟩ := fresh f (tailMap q) hf nq (fun n =>
    (lt_or_ge n d).imp (drop_tail q n) (fd n))
  apply cancel_unit I (unit ⟨_,ht⟩)
  change inc (tailMap q + f * t) * x ∈ I
  rw [map_add,map_mul,add_mul]
  exact I.add_mem hx (I.mul_mem_right _ (I.mul_mem_right _ fi))

attribute [local instance] MvPolynomial.algebraMvPolynomial

def test (d : ℕ) (I : Ideal (H k)) : Ideal (D d k) :=
  Ideal.map (algebraMap (W d k) (D d k)) (I.comap (inc.comp join))

theorem test_mono (d : ℕ) : Monotone (test (k := k) d) :=
  fun _ _ h => Ideal.map_mono (Ideal.comap_mono h)

theorem reflect {f : B k} (hf : f ≠ 0) (fd : ∀ n ≥ d, drop n n f = f)
    {I J : Ideal (H k)} (fj : inc f ∈ J) (le : test d I ≤ test d J) : I ≤ J := by
  intro x hx
  obtain ⟨p,s,hs⟩ := denom x
  obtain ⟨t,rfl⟩ := join_onto d p
  have ht : t ∈ I.comap (inc.comp join) := by
    change inc (join t) ∈ I
    rw [← hs]
    exact I.mul_mem_right _ hx
  have hd : algebraMap (W d k) (D d k) t ∈ test d J := le (Ideal.mem_map_of_mem _ ht)
  let M := (nonZeroDivisors (U d k)).map (C (σ := Early d))
  have loc : IsLocalization M (D d k) :=
    MvPolynomial.isLocalization _ (FractionRing (U d k))
  obtain ⟨b,hb,hm⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M
    (D d k) _ t).mp hd
  obtain ⟨q,hq,rfl⟩ := Submonoid.mem_map.mp hb
  change inc (join (C q * t)) ∈ J at hm
  rw [map_mul,join_c,map_mul,← hs] at hm
  apply cancel_unit J (unit s)
  rw [mul_comm]
  exact cancel_tail hf fd J fj q (mem_nonZeroDivisors_iff_ne_zero.mp hq) hm

instance noether (k : Type) [Field k] : IsNoetherianRing (H k) := by
  rw [isNoetherianRing_iff,isNoetherian_iff,wellFoundedGT_iff_monotone_chain_condition]
  intro F
  by_cases ex : ∃ n, ∃ x ∈ F n, x ≠ 0
  · obtain ⟨n,x,hx,hne⟩ := ex
    obtain ⟨f,s,hs⟩ := denom x
    have hf : f ≠ 0 := fun h => (mul_ne_zero hne (unit s).ne_zero)
      (hs.trans (by rw [h,map_zero]))
    have fnn : inc f ∈ F n := hs ▸ (show x * inc s.val ∈ F n from
      Ideal.mul_mem_right _ (F n) hx)
    obtain ⟨d,fd⟩ := drop_high f
    have : IsNoetherianRing (FractionRing (U d k)) := by infer_instance
    have : IsNoetherianRing (D d k) := by infer_instance
    obtain ⟨a,ha⟩ := stop_of_acc ((test_mono d).comp F.monotone)
    let m := max n a
    have am : a ≤ m := le_max_right _ _
    refine ⟨m,fun l hl => le_antisymm (F.monotone hl) ?_⟩
    exact reflect hf fd (F.monotone (le_max_left n a) fnn)
      (le_of_eq ((ha l (am.trans hl)).symm.trans (ha m am)))
  · refine ⟨0,fun n _ => le_antisymm (F.monotone (Nat.zero_le _)) ?_⟩
    intro z hz
    by_cases h : z = 0
    · rw [h]; exact (F 0).zero_mem
    · exact (ex ⟨n,z,hz,h⟩).elim

end RingResearch.Height.Nagata
