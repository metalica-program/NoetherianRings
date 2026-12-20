module

public import RingResearch.NHPrime

@[expose] public section


/-!
# Realizing arbitrarily long prime chains below a single maximal ideal
-/

namespace RingResearch.Height

open MulOpposite

def Tall {R : Type} [Ring R] (P : Ideal R) : Prop :=
  ∀ n : ℕ, ∃ Q : Fin (n+1) → Ideal R,
    StrictMono Q ∧ Q 0 = ⊥ ∧ ∀ i, (Q i).IsTwoSided ∧ (Q i).IsPrime ∧ Q i < P

def Blocks {H : Type} [CommRing H] (σ : RingAut H) : Prop :=
  ∀ n : ℕ, ∃ J : Fin (n+1) → Ideal H,
    StrictMono J ∧ J 0 = ⊥ ∧ ∀ i, (J i).IsPrime ∧ Invariant σ (J i)

namespace Poly

variable {H T k : Type} [CommRing H] [Ring T] [Field k] [Algebra k H] {σ : RingAut H}
variable (E : Poly σ T) (S : Separates k σ)

def cut (J : Ideal H) (h : Invariant σ J) : Ideal (E.small S) :=
  (E.extIdeal J h).comap (E.small S).subtype

instance cut_two (J : Ideal H) (h : Invariant σ J) : (E.cut S J h).IsTwoSided :=
  inferInstanceAs (Ideal.comap _ (E.extIdeal J h)).IsTwoSided

theorem w_mem_iff (J : Ideal H) (h : Invariant σ J) (a : H) :
    (⟨E.w * E.C a,E.wmul_mem S _⟩ : E.small S) ∈ E.cut S J h ↔ a ∈ J := by
  change E.w * E.C a ∈ E.extIdeal J h ↔ _
  constructor
  · intro hh
    have hz : E.coeff 0 (E.w * E.C a) ∈ J := hh _
    rw [w,sub_mul,one_mul,map_sub,E.coeff_X_zero,zero_sub,show E.C a = E.term 0 a from rfl,
      E.same] at hz
    simpa using J.neg_mem hz
  · exact fun ha => (E.extIdeal J h).mul_mem_left _ ((E.const_mem J h a).mpr ha)

theorem cut_strict {I J : Ideal H} (hi : Invariant σ I) (hj : Invariant σ J)
    (lt : I < J) : E.cut S I hi < E.cut S J hj := by
  apply lt_of_le_not_ge
  · exact fun x hx i => lt.le (hx i)
  · intro h
    apply lt.not_ge
    exact fun a ha => (E.w_mem_iff S I hi a).mp (h ((E.w_mem_iff S J hj a).mpr ha))

theorem cut_bot (hb : Invariant σ ⊥) : E.cut S ⊥ hb = ⊥ := by
  apply le_bot_iff.mp
  intro z hz
  apply Ideal.mem_bot.mpr
  apply Subtype.ext
  apply E.ext
  intro i
  change E.coeff i z.val = E.coeff i 0
  rw [map_zero]
  exact Ideal.mem_bot.mp (hz i)

variable [Nontrivial H]

theorem aug_surj : Function.Surjective (E.aug S) := by
  intro c
  let z : E.small S := ⟨_,E.scalar_mem S c⟩
  refine ⟨z,?_⟩
  obtain ⟨t,ht⟩ := E.rep S z
  exact E.scalar_unique (s := t) (t := 0) (ht.trans (by simp [z]))

theorem w_in_ker (t : T) : (⟨_,E.wmul_mem S t⟩ : E.small S) ∈ RingHom.ker (E.aug S) := by
  obtain ⟨s,hs⟩ := E.rep S ⟨_,E.wmul_mem S t⟩
  exact E.scalar_unique (s := s) (t := t) (hs.trans (by simp))

theorem cut_below {J : Ideal H} (h : Invariant σ J) (p : J.IsPrime) :
    E.cut S J h < RingHom.ker (E.aug S) := by
  apply lt_of_le_not_ge
  · intro z hz
    obtain ⟨t,ht⟩ := E.rep S z
    let a := algebraMap k H (E.aug S z)
    have hh : E.C a + E.w * t ∈ E.extIdeal J h := ht.symm ▸
      (show z.val ∈ E.extIdeal J h from hz)
    obtain ⟨n,hn⟩ := E.finite t
    have ct (m : ℕ) (hm : E.coeff (m+1) t ∈ J) : E.coeff m t ∈ J := by
      have hc : E.coeff (m+1) (E.term 0 a + (E.X - 1) * t) ∈ J := hh _
      rw [map_add,E.other (Nat.succ_ne_zero m),zero_add,sub_mul,one_mul,map_sub,E.coeff_X] at hc
      exact (h _).mp ((J.sub_mem_iff_left hm).mp hc)
    have ht0 : E.coeff 0 t ∈ J := by
      have step (m) (hm : E.coeff m t ∈ J) : E.coeff 0 t ∈ J := by
        induction m with
        | zero => exact hm
        | succ m ih => exact ih (ct m hm)
      exact step (n+1) (by rw [hn _ (Nat.lt_succ_self _)]; exact J.zero_mem)
    have hc : E.coeff 0 (E.term 0 a + (E.X - 1) * t) ∈ J := hh _
    rw [map_add,E.same,sub_mul,one_mul,map_sub,E.coeff_X_zero,zero_sub,← sub_eq_add_neg] at hc
    change E.aug S z = 0
    by_contra nz
    exact p.ne_top (J.eq_top_of_isUnit_mem ((J.sub_mem_iff_left ht0).mp hc)
      ((isUnit_iff_ne_zero.mpr nz).map (algebraMap k H)))
  · intro hle
    exact (J.ne_top_iff_one.mp p.ne_top)
      ((E.w_mem_iff S J h 1).mp (hle (E.w_in_ker S _)))

theorem tall (b : Blocks σ) : Tall (RingHom.ker (E.aug S)) := by
  intro n
  obtain ⟨J,hj,h0,hp⟩ := b n
  refine ⟨fun i => E.cut S (J i) (hp i).2,fun i j h => E.cut_strict S _ _ (hj h),?_,?_⟩
  · exact (show ∀ (I : Ideal H) (h : Invariant σ I), I = ⊥ → E.cut S I h = ⊥ by
      rintro _ h rfl; exact E.cut_bot S h) _ _ h0
  · intro i
    have := E.ext_prime (hp i).2 (hp i).1
    exact ⟨inferInstance,Ideal.comap_isPrime _ _,E.cut_below S (hp i).2 (hp i).1⟩

end Poly
end RingResearch.Height
