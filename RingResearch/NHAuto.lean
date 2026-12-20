module

public import RingResearch.NHBlocks

@[expose] public section


/-!
# Diagonal scaling and its extension to the block localization
-/

noncomputable section
namespace RingResearch.Height.Nagata
open MvPolynomial

variable {k : Type} [Field k] (u : Idx → k) (hu : ∀ i, u i ≠ 0)

def scale : B k →ₐ[k] B k := aeval (fun i => C (u i) * X i)

theorem scale_x (i : Idx) : scale u (X i) = C (u i) * X i := by rw [scale,aeval_X]

theorem scale_c (c : k) : scale u (C c) = C c := by rw [scale,aeval_C]; rfl

theorem scale_comp (v : Idx → k) (h : ∀ i, v i * u i = 1) :
    (scale u).comp (scale v) = AlgHom.id k (B k) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,scale_x,map_mul,scale_c,scale_x,← mul_assoc,← map_mul,h,map_one,one_mul]
  rfl

def aut (hu : ∀ i, u i ≠ 0) : RingAut (B k) :=
  (AlgEquiv.ofAlgHom (scale u) (scale (fun i => (u i)⁻¹))
    (scale_comp _ _ (fun i => inv_mul_cancel₀ (hu i)))
    (scale_comp _ _ (fun i => mul_inv_cancel₀ (hu i)))).toRingEquiv

theorem drop_scale (n j : ℕ) (f : B k) :
    drop n j (scale u f) = scale u (drop n j f) := by
  have hh : (drop n j).comp (scale u) = (scale u).comp (drop n j) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,scale_x,map_mul,drop_c,drop_x]
    split
    · rw [mul_zero,map_zero]
    · rw [scale_x]
  exact DFunLike.congr_fun hh f

theorem drop_aut (n j : ℕ) (f : B k) :
    drop n j (aut u hu f) = aut u hu (drop n j f) := drop_scale u n j f

theorem aut_S : (S k).map (aut u hu).toMonoidHom = S k := by
  have eqv (f : B k) : aut u hu f ∈ S k ↔ f ∈ S k := by
    change (∀ n, drop n n (aut u hu f) ≠ 0) ↔ (∀ n, drop n n f ≠ 0)
    simp only [drop_aut,ne_eq,map_eq_zero_iff _ (aut u hu).injective]
  ext f
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact (eqv g).mpr hg
  · intro hf
    obtain ⟨g,rfl⟩ := (aut u hu).surjective f
    exact ⟨g,(eqv g).mp hf,rfl⟩

def σ (hu : ∀ i, u i ≠ 0) : RingAut (H k) :=
  IsLocalization.ringEquivOfRingEquiv (H k) (H k) (aut u hu) (aut_S u hu)

theorem act (f : B k) : σ u hu (inc f) = inc (aut u hu f) :=
  IsLocalization.ringEquivOfRingEquiv_eq (aut_S u hu) f

theorem base (c : k) : algebraMap k (H k) c = inc (C c) :=
  IsScalarTower.algebraMap_apply k (B k) (H k) c

theorem fixed (c : k) : σ u hu (algebraMap k (H k) c) = algebraMap k (H k) c := by
  rw [base,act]
  exact congrArg inc (scale_c _ _)

abbrev Exp := Idx →₀ ℕ

def wt (d : Exp) : k := d.prod fun i n => u i ^ n

def mono (k : Type) [Field k] (d : Exp) := inc (monomial d (1:k))

theorem action (d : Exp) :
    σ u hu (mono k d) = algebraMap k (H k) (wt u d) * mono k d := by
  rw [mono,act,base,← map_mul]
  apply congrArg inc
  change scale u (monomial d 1) = C (wt u d) * monomial d 1
  rw [scale,aeval_monomial,map_one,one_mul,monomial_eq,map_one,one_mul,wt,map_finsuppProd]
  simp only [map_pow,mul_pow,Finsupp.prod_mul]

theorem repr (p : B k) (s : Finset Exp) (hs : p.support ⊆ s) :
    (∑ i ∈ s, algebraMap k (H k) (p.coeff i) * mono k i) = inc p := by
  simp only [mono,base,← map_mul,C_mul_monomial,mul_one,← map_sum]
  apply congrArg inc
  exact (Finset.sum_subset hs (fun i _ hi =>
    monomial_eq_zero.mpr (notMem_support_iff.mp hi))).symm.trans p.as_sum.symm

def diagonal (hu : ∀ i, u i ≠ 0) (hd : Function.Injective (wt u))
    (hn : ∀ d, wt u d ≠ 0) : Diagonal k Exp (σ u hu) where
  e := mono k
  weight := wt u
  distinct := hd
  nonzero := hn
  fixed := fixed u hu
  action := action u hu
  fraction := by
    classical
    intro x
    obtain ⟨f,s,h⟩ := denom x
    refine ⟨s.val.support ∪ f.support,s.val.coeff,f.coeff,?_,?_⟩
    · rw [repr _ _ Finset.subset_union_left]
      exact unit s
    · rw [repr _ _ Finset.subset_union_left,repr _ _ Finset.subset_union_right,mul_comm,h]

end RingResearch.Height.Nagata
