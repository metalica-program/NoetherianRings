module

public import RingResearch.ACScan

@[expose] public section


/-!
# Highest vertical exponent in the normal form
-/

namespace RingResearch.Infinite
variable {A F : Type} [Ring A] [Field F] {u : F →+* A} {K L : Subfield F}
  {B E : Subring A} {T : A} {V : AddSubgroup A}

def block (u : F →+* A) (L : Subfield F) (T : A) (B : Subring A) (n : ℕ) :=
  spanR (scalar u L) {w | ∃ b ∈ B, ∃ e < n, b*T^e = w}

namespace block
variable {n m e : ℕ} {b y : A} {f : F}

theorem term (hb : b ∈ B) (he : e < n) (hf : f ∈ L) :
    b*T^e*u f ∈ block u L T B n :=
  spanR.mul (show b*T^e ∈ {w | ∃ b ∈ B, ∃ e < n, b*T^e = w} from ⟨_,hb,_,he,rfl⟩)
    (scalar.mk hf)

theorem ind {Q : A → Prop} (z : Q 0)
    (add : ∀ b ∈ B, ∀ e < n, ∀ f ∈ L, ∀ y, Q y → Q (b*T^e*u f+y))
    (hy : y ∈ block u L T B n) : Q y := by
  refine spanR.ind z ?_ hy
  rintro _ ⟨b,hb,e,he,rfl⟩ t ht
  obtain ⟨f,hf,rfl⟩ := scalar_in.mp ht
  exact add b hb e he f hf

theorem mono (le : n ≤ m) : block u L T B n ≤ block u L T B m := by
  apply spanR.mono
  rintro _ ⟨b,hb,e,he,rfl⟩
  exact ⟨b,hb,e,he.trans_le le,rfl⟩

theorem exists_bound (hy : y ∈ rows u L T B) : ∃ n, y ∈ block u L T B n := by
  refine rows.ind (Q := fun a => ∃ n, a ∈ block u L T B n) ⟨0,(block _ _ _ _ _).zero_mem⟩ ?_ hy
  rintro b hb e f hf a ⟨n,hn⟩
  exact ⟨max n (e+1),(block _ _ _ _ _).add_mem
    (term hb (Nat.lt_of_succ_le (le_max_right _ _)) hf) (mono (le_max_left _ _) hn)⟩

theorem zero (hy : y ∈ block u L T B 0) : y = 0 :=
  ind (Q := fun a => a = 0) rfl (fun _ _ _ e => (Nat.not_lt_zero _ e).elim) hy

theorem rows_le (n) : block u L T B n ≤ rows u L T B := by
  apply spanR.mono
  rintro _ ⟨b,hb,e,_,rfl⟩
  exact ⟨b,hb,e,rfl⟩

theorem move (b T a : A) (e : ℕ) :
    b*T^e*a*T = b*T^(e+1)*a - b*T^e*br a T := by
  rw [pow_succ,br_eq]; noncomm_ring

theorem mulT (d : ∀ f ∈ L, br (u f) T ∈ scalar u L)
    (hy : y ∈ block u L T B n) : y*T ∈ block u L T B (n+1) := by
  let V := block u L T B (n+1)
  refine ind (Q := fun a => a*T ∈ V) (by rw [zero_mul]; exact V.zero_mem) ?_ hy
  intro a ha e he f hf z ih
  obtain ⟨g,hg,eg⟩ := scalar_in.mp (d _ hf)
  rw [add_mul,move,← eg]
  exact V.add_mem (V.sub_mem (term ha (Nat.succ_lt_succ he) hf)
    (term ha (by omega : e < n+1) hg)) ih

theorem commute (d : ∀ f ∈ L, br (u f) T ∈ scalar u L)
    (hb : b ∈ B) (hf : f ∈ L) (n : ℕ) :
    b*T^n*u f - b*u f*T^n ∈ block u L T B n := by
  induction n with
  | zero => rw [pow_zero,mul_one,mul_one,sub_self]; exact (block _ _ _ _ _).zero_mem
  | succ n ih =>
    obtain ⟨g,hg,eg⟩ := scalar_in.mp (d _ hf)
    have e : b*T^(n+1)*u f - b*u f*T^(n+1) =
        (b*T^n*u f - b*u f*T^n)*T + b*T^n*u g := by
      rw [sub_mul,move,eg,pow_succ]; noncomm_ring
    rw [e]
    exact (block _ _ _ _ _).add_mem (mulT d ih) (term hb (Nat.lt_succ_self _) hg)

theorem leading (d : ∀ f ∈ L, br (u f) T ∈ scalar u L)
    (hy : y ∈ block u L T B (n+1)) :
    ∃ b ∈ spanR (scalar u L) B, y-b*T^n ∈ block u L T B n ∧
      Sends (pick B u L T (n+1)) (y*T) b := by
  let W := block u L T B n
  let P := pick B u L T (n+1)
  refine ind (Q := fun a => ∃ b ∈ spanR (scalar u L) B, a-b*T^n ∈ W ∧ Sends P (a*T) b)
    ⟨0,(spanR _ _).zero_mem,by simp,by rw [zero_mul]; exact Sends.zero _⟩ ?_ hy
  rintro a ha e he f hf z ⟨b,hb,bz,ez⟩
  obtain ⟨g,hg,eg⟩ := scalar_in.mp (d _ hf)
  have h' := (pick.term (T := T) (u := u) ha (n+1) (e+1) hf).sub
    (pick.term (T := T) (u := u) ha (n+1) e hg)
  rw [ite_eq_right (by omega : n+1 ≠ e),sub_zero,eg,← move] at h'
  by_cases h : e = n
  · subst e
    rw [ite_eq_left rfl] at h'
    refine ⟨a*u f+b,(spanR _ _).add_mem (spanR.mul ha (scalar.mk hf)) hb,?_,?_⟩
    · rw [add_mul,add_sub_add_comm]
      exact W.add_mem (commute d ha hf _) bz
    · rw [add_mul]; exact h'.add ez
  · rw [ite_eq_right (by omega : n+1 ≠ e+1)] at h'
    refine ⟨b,hb,?_,?_⟩
    · rw [add_sub_assoc]
      exact W.add_mem (term ha (by omega : e < n) hf) bz
    · rw [add_mul]; exact h'.add' ez

end block
end RingResearch.Infinite
