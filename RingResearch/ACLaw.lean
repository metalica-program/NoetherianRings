module

public import RingResearch.ACGlobal

@[expose] public section


/-!
# Compatibility of all pairs of derivations on every future block
-/

noncomputable section
namespace RingResearch.Infinite.Space
variable {F : Type} [Field F] (p : Space Var F) {i n m : ℕ} {f : F}

def Law (i n : ℕ) (f : F) :=
  p.D i (p.D n f) - p.D n (p.D i f) = -(p.D i (p.h n)*p.G n 0 1)*p.D n f

theorem law_old (i : ℕ) (hf : f ∈ p.K n) : p.Law i n f := by
  rw [Law,p.D_kill _ hf,p.D_kill n (p.D_stay _ _ _ hf),map_zero,sub_zero,mul_zero]

theorem law_here (hi : i < n) (hf : f ∈ p.W n) : p.Law i n f := by
  rw [Law,p.D_vert _ hf,p.D_extra hi (p.vw hf),p.D_extra hi hf,
    p.deriv n,p.D_kill n (p.D_stay i _ _ (p.hm n)),p.D_vert n (p.dw hf),
    zero_mul,zero_add,← mul_sub,p.delta_v]
  ring

theorem law_later (hi : i < n) (hn : n < m) (h : p.Law i n (p.h m)) (hf : f ∈ p.W m) :
    p.Law i n f := by
  rw [Law,p.D_extra hn hf,p.D_extra (hi.trans hn) hf,
    p.deriv i (p.D n (p.h m)),p.deriv n (p.D i (p.h m)),
    p.D_extra (hi.trans hn) (p.dw hf),p.D_extra hn (p.dw hf)]
  unfold Law at h
  linear_combination p.delta m f * h

theorem law_ext (i n : ℕ) {s : Set Var} (h : ∀ z ∈ s, p.Law i n (p.X z))
    (hf : f ∈ p.pool s) : p.Law i n f :=
  p.agree ((p.deriv i).comm (p.deriv n))
    ((p.deriv n).scale (-(p.D i (p.h n)*p.G n 0 1))) h hf

theorem law_K (hi : i < n) (m : ℕ) : ∀ f ∈ p.K m, p.Law i n f := by
  induction m with
  | zero => exact fun _ hf => p.law_old i (p.km (Nat.zero_le _) hf)
  | succ m ih =>
    intro f hf
    apply p.law_ext i n _ hf
    rintro ⟨j,v⟩ hj
    have le := Nat.le_of_lt_succ (show j < m+1 from hj)
    rcases le.eq_or_lt with he|lt
    · subst j
      rcases lt_trichotomy m n with h|rfl|h
      · exact p.law_old i (p.km h (p.inK m v))
      · exact p.law_here hi (p.inW _ v)
      · exact p.law_later hi h (ih _ (p.hm m)) (p.inW _ v)
    · exact ih _ (p.km lt (p.inK _ v))

theorem law (hi : i < n) (f) : p.Law i n f := by
  apply p.law_ext i n _ (p.total f)
  rintro ⟨m,v⟩ _
  exact p.law_K hi (m+1) _ (p.inK _ v)

end RingResearch.Infinite.Space
