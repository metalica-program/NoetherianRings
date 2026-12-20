module

public import RingResearch.NHSkew

@[expose] public section


/-!
# A left and right Hilbert basis proof for skew polynomials
-/

namespace RingResearch.Height
open MulOpposite

def Stops {X : Type} (f : ℕ → X) := ∃ n, ∀ m, n ≤ m → f n = f m

theorem stop_of_acc {X : Type} [PartialOrder X] [WellFoundedGT X]
    {f : ℕ → X} (h : Monotone f) : Stops f :=
  WellFoundedGT.monotone_chain_condition ⟨f,h⟩

theorem stop_grid {X : Type} [PartialOrder X] [WellFoundedGT X] (f : ℕ → ℕ → X)
    (hi : ∀ j, Monotone (fun i => f i j)) (hj : ∀ i, Monotone (f i)) :
    ∃ n, ∀ m, n ≤ m → ∀ j, f n j = f m j := by
  have hmono {i k j l : ℕ} (h₁ : i ≤ k) (h₂ : j ≤ l) : f i j ≤ f k l :=
    (hi j h₁).trans (hj k h₂)
  obtain ⟨d,hd⟩ := stop_of_acc (f := fun i => f i i) (fun _ _ h => hmono h h)
  have st (j : ℕ) : ∃ k, ∀ m, k ≤ m → f k j = f m j := stop_of_acc (hi j)
  choose k hk using st
  let n := max d ((Finset.range d).sup k)
  have hn : d ≤ n := le_max_left _ _
  refine ⟨n,?_⟩
  intro m hm j
  by_cases hj' : j < d
  · have hkn : k j ≤ n := le_max_of_le_right (Finset.le_sup (f := k) (Finset.mem_range.mpr hj'))
    exact (hk j n hkn).symm.trans (hk j m (hkn.trans hm))
  · have hdj := le_of_not_gt hj'
    apply le_antisymm (hi j hm)
    calc f m j ≤ f (max m j) (max m j) := hmono (le_max_left _ _) (le_max_right _ _)
         _ = f d d := (hd _ (le_max_of_le_right hdj)).symm
         _ ≤ f n j := hmono hn hdj

variable {H T : Type} [CommRing H] [Ring T] {σ : RingAut H}

namespace Poly
variable (E : Poly σ T)

theorem coeff_C (n : ℕ) (a : H) (x : T) : E.coeff n (E.C a * x) = a * E.coeff n x := by
  induction x using E.induction with
  | hz => simp
  | ha u v hu hv => rw [mul_add,map_add,hu,hv,map_add,mul_add]
  | ht i b =>
    rw [E.C_term]
    by_cases hi : n = i
    · subst i; rw [E.same,E.same]
    · rw [E.other hi,E.other hi,mul_zero]

theorem coeff_X (n : ℕ) (x : T) : E.coeff (n+1) (E.X * x) = σ (E.coeff n x) := by
  induction x using E.induction with
  | hz => simp
  | ha u v hu hv => rw [mul_add,map_add,hu,hv,map_add,map_add]
  | ht i b =>
    rw [E.X_term]
    by_cases hi : n = i
    · subst i; rw [E.same,E.same]
    · rw [E.other (show n+1 ≠ i+1 by omega),E.other hi,map_zero]

theorem coeff_X_zero (x : T) : E.coeff 0 (E.X * x) = 0 := by
  induction x using E.induction with
  | hz => simp
  | ha u v hu hv => rw [mul_add,map_add,hu,hv,zero_add]
  | ht i b => rw [E.X_term,E.other (Nat.succ_ne_zero i).symm]

theorem fit_X {n : ℕ} {x : T} (hx : E.Fits x n) : E.Fits (E.X*x) (n+1) := by
  rintro (_|i) hi
  · omega
  · rw [E.coeff_X,hx i (by omega),map_zero]

/-- Normalize the left coefficient by the inverse action before taking it.
This makes multiplication on the left by X preserve the normalized value. -/
def headIdeal (I : Ideal T) (n : ℕ) : Ideal H where
  carrier := {a | ∃ x ∈ I, E.Fits x n ∧ E.coeff n x = (σ^n) a}
  zero_mem' := ⟨0,I.zero_mem,fun _ _ => map_zero _,by rw [map_zero,map_zero]⟩
  add_mem' := by
    rintro a b ⟨x,hx,fx,ex⟩ ⟨y,hy,fy,ey⟩
    exact ⟨x+y,I.add_mem hx hy,fun i hi => by rw [map_add,fx i hi,fy i hi,zero_add],
      by rw [map_add,ex,ey,map_add]⟩
  smul_mem' := by
    rintro a b ⟨x,hx,fx,ex⟩
    refine ⟨E.C ((σ^n) a)*x,I.mul_mem_left _ hx,?_,?_⟩
    · intro i hi
      rw [E.coeff_C,fx i hi,mul_zero]
    · rw [E.coeff_C,ex,smul_eq_mul,map_mul]

theorem head_mono (I : Ideal T) : Monotone (E.headIdeal I) := by
  apply monotone_nat_of_le_succ
  rintro n a ⟨x,hx,fx,ex⟩
  exact ⟨E.X*x,I.mul_mem_left _ hx,E.fit_X fx,by rw [E.coeff_X,ex,pow_succ',RingAut.mul_apply]⟩

theorem head_ideal_mono (n : ℕ) {I J : Ideal T} (h : I ≤ J) :
    E.headIdeal I n ≤ E.headIdeal J n := by
  rintro a ⟨x,hx,fx,ex⟩
  exact ⟨x,h hx,fx,ex⟩

theorem eq_of_head {I J : Ideal T} (h : I ≤ J)
    (he : ∀ n, E.headIdeal I n = E.headIdeal J n) : I = J := by
  apply le_antisymm h
  intro x hx
  obtain ⟨n,hn⟩ := E.finite x
  change E.Fits x n at hn
  induction n generalizing x with
  | zero =>
    have ha : (σ^0).symm (E.coeff 0 x) ∈ E.headIdeal J 0 :=
      ⟨x,hx,hn,(RingEquiv.apply_symm_apply _ _).symm⟩
    rw [← he] at ha
    obtain ⟨y,hy,fy,ey⟩ := ha
    rw [RingEquiv.apply_symm_apply] at ey
    have hh : x = y := by
      apply E.ext
      rintro (_|i)
      · exact ey.symm
      · rw [hn _ (Nat.succ_pos _),fy _ (Nat.succ_pos _)]
    exact hh.symm ▸ hy
  | succ n ih =>
    have ha : (σ^(n+1)).symm (E.coeff (n+1) x) ∈ E.headIdeal J (n+1) :=
      ⟨x,hx,hn,(RingEquiv.apply_symm_apply _ _).symm⟩
    rw [← he] at ha
    obtain ⟨y,hy,fy,ey⟩ := ha
    rw [RingEquiv.apply_symm_apply] at ey
    apply (I.sub_mem_iff_left hy).mp
    apply ih (J.sub_mem hx (h hy))
    intro i hi
    rw [map_sub]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with he' | hi'
    · subst i; rw [ey,sub_self]
    · rw [hn _ hi',fy _ hi',sub_self]

include E in
theorem noeth [IsNoetherianRing H] : IsNoetherianRing T := by
  rw [isNoetherianRing_iff,isNoetherian_iff,wellFoundedGT_iff_monotone_chain_condition]
  intro f
  obtain ⟨n,hn⟩ := stop_grid (fun i j => E.headIdeal (f i) j)
    (fun j _ _ h => E.head_ideal_mono j (f.monotone h)) (fun i => E.head_mono (f i))
  exact ⟨n,fun m h => E.eq_of_head (f.monotone h) (hn m h)⟩

end Poly
end RingResearch.Height
