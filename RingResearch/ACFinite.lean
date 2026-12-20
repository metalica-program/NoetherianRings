module

public import RingResearch.ACFamily

@[expose] public section


/-!
# Finite operator rings: domain, simplicity, both chain conditions
-/

namespace RingResearch.Infinite

variable {A F : Type} [Ring A] [Field F]

theorem Frame.good {B E K : Subring A} (a : Frame E K B) (rat : Rational K)
    (cl : Clean K) (reg : Regular K) (rev : Regular K.op) :
    Clean B ∧ Regular B ∧ Regular B.op := by
  induction a with
  | base => exact ⟨cl,reg,rev⟩
  | step kb be ht hx s _ ih =>
    exact (s.shrink be (kb ht) hx (rat.inc kb)).both ih.1 ih.2.1 ih.2.2

namespace Family
variable (p : Family A F)

theorem total {i n} (h : i < n) : p.u (p.t i) ∈ p.k n :=
  scalar.mk (p.inc h (p.tm i))

theorem coef {i n} (_ : i < n) : p.u (p.Xd i (p.h n)) ∈ p.k n :=
  scalar.mk (p.deriv i n _ (p.hm n))

theorem factor {i m n} (h : i < m) (mn : m < n) :
    p.u (p.Xd i (p.h m)) * p.u ((p.jet m).g 0) ∈ p.k n :=
  (p.k n).mul_mem (p.ki (Nat.le_of_lt mn) (p.coef h)) (p.ki mn (scalar.mk ((p.jet m).gl 0)))

theorem rat [CharZero F] (n l) : Rational (p.seg n l) :=
  (scalar.rat p.u _).inc (p.ks n l)

theorem slice [CharZero F] {i n l} (li : l ≤ i) (hi : i < n) :
    Slice (p.seg n l) (p.u (p.t i)) (p.X i) :=
  ⟨p.ks _ _ (p.total hi),p.segX li hi,p.unit i,fun _ hz => p.finite n l _ hz,p.rat _ _⟩

theorem later {l n} (h : l < n) :
    p.seg n (l+1) ≤ central (p.seg n l) (p.u (p.t l)) := by
  apply p.seg_le
  · exact fun _ hf => ⟨p.ks _ _ hf,scalar.com (p.total h) hf⟩
  · intro i hi hin
    exact ⟨p.segX (by omega) hin,p.br_old hi (scalar.mk (p.tm l))⟩

theorem normalizes (n l : ℕ) : p.seg n (l+1) ≤ stable (p.seg n (l+1)) (p.X l) := by
  apply p.seg_le
  · exact fun _ hf => ⟨p.ks _ _ hf,p.ks _ _ (p.all_field _ _ _ hf)⟩
  · intro i hi hin
    refine ⟨p.segX hi hin,?_⟩
    rw [br_flip,p.on_ops _ _ hi,neg_neg]
    exact (p.seg _ _).mul_mem (p.segX hi hin) (p.ks _ _ (p.factor hi hin))

theorem next [CharZero F] {l n} (le : l < n) :
    central (p.seg n l) (p.u (p.t l)) = p.seg n (l+1) := by
  refine (p.slice le_rfl le).coefficients (p.later le) ?_
    (fun _ hx => (p.normalizes _ _ hx).2)
  intro V lv hx
  apply p.seg_le ((p.ks _ _).trans lv)
  intro i hi hin
  rcases hi.eq_or_lt with eq|lt
  · rwa [← eq]
  · exact lv (p.segX lt hin)

theorem frame [CharZero F] {n m} (le : n ≤ m) :
    Frame (p.D m) (p.k n) (p.D n) := by
  have main (l : ℕ) (hl : l ≤ n) : Frame (p.D m) (p.k n) (p.seg n l) := by
    induction hl using Nat.decreasingInduction with
    | self =>
      rw [p.seg_base]
      exact .base ((p.ki le).trans (p.kd m))
    | of_succ l hl ih =>
      have b : p.seg n l ≤ p.D m :=
        (p.seg_le (p.kd n) (fun _ _ h => p.dx h)).trans (p.mono le)
      exact .step (p.ks _ _) b (p.total hl) (p.segX le_rfl hl)
        (p.slice (Nat.zero_le _) (lt_of_lt_of_le hl le)) (by rw [p.next hl]; exact ih)
  exact main 0 (Nat.zero_le _)

theorem good [CharZero F] (n) : Clean (p.D n) ∧ Regular (p.D n) ∧ Regular (p.D n).op :=
  (p.frame (le_refl n)).good (scalar.rat p.u _) (scalar.clean _ _)
    (scalar.reg _ _) (scalar.rev _ _)

theorem simple [CharZero F] (n) : Simple (p.D n) := (p.frame (le_refl n)).simple

theorem protect [CharZero F] [Nontrivial A] {m n} (h : m < n) :
    ∀ z ∈ p.D m, z ≠ 0 → Protected p.u (p.K n) (p.h n) z := by
  obtain ⟨a,e⟩ := p.test _ _ h
  apply a.detects (p.seg m) (p.seg_base m)
  intro i hi
  exact ⟨_,_,p.slice le_rfl hi,p.next hi,by rw [p.on_field,e i hi]⟩

end Family
end RingResearch.Infinite
