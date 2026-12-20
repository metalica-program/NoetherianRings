module

public import RingResearch.ACTest

@[expose] public section


/-!
# The triangular test protects all nonzero elements simultaneously
-/

namespace RingResearch.Infinite
open MulOpposite

variable {A F : Type} [Ring A] [Field F] {u : F →+* A} {K L : Subfield F}
  {i m : ℕ} {h : F}

theorem Slice.div_right {B : Subring A} {t x : A}
    (s : Slice B t x) {a : A} (ha : a ∈ B) {n}
    (he : cut t (n+2) a = 0) : ∃ d ∈ central B t, ∃ b ∈ B, cut t (n+1) b = 0 ∧ a = d+b*x := by
  have h : cut (-op t) (n+2) (op a) = 0 := by rw [cut_op_neg,he,op_zero]
  obtain ⟨d,hd,b,hb,be,e⟩ := s.rev.div_bound (show op a ∈ B.op from ha) h
  rw [Slice.central_op] at hd
  exact ⟨d.unop,hd,b.unop,hb,op_injective (by rw [← cut_op_neg,op_unop,be,op_zero]),
    congrArg unop e⟩

namespace Test
variable [CharZero F] {t : Test K L m}

theorem advance {B : Subring A} {y X : A} (hi : i < m)
    (s : Slice B y X) (v : br (u h) X = u (t.v i))
    (old : ∀ a ∈ central B y, a ≠ 0 → t.Marked u h (i+1) a) :
    ∀ p ∈ B, p ≠ 0 → t.Marked u h i p := by
  intro p hp ne
  obtain ⟨n,hn⟩ := s.finite _ hp
  induction n generalizing p with
  | zero =>
    obtain ⟨k,f,e,c⟩ := old p ⟨hp,hn⟩ ne
    exact ⟨k,f,e,c.down⟩
  | succ n ih =>
    obtain ⟨a,ha,b,hb,e,rfl⟩ := s.div_right hp hn
    exact combine hi v (old _ ha) (fun nb => ih _ hb nb e) ne

theorem detects [Nontrivial A] (t : Test K L m) (D : ℕ → Subring A)
    (base : D m = scalar u K)
    (steps : ∀ i < m, ∃ y X, Slice (D i) y X ∧ central (D i) y = D (i+1) ∧
      br (u h) X = u (t.v i)) :
    ∀ p ∈ D 0, p ≠ 0 → Protected u L h p := by
  have main (i) (hi : i ≤ m) : ∀ p ∈ D i, p ≠ 0 → t.Marked u h i p := by
    induction hi using Nat.decreasingInduction with
    | self =>
      rw [base]
      intro p hp np
      obtain ⟨f,hf,rfl⟩ := scalar_in.mp hp
      exact ⟨0,f,rfl,t.color hf (fun e => np (by rw [e,map_zero]))⟩
    | of_succ i hi ih =>
      obtain ⟨y,X,s,e,v⟩ := steps i hi
      exact advance hi s v (by rw [e]; exact ih)
  exact fun p hp np => (main 0 (Nat.zero_le _) p hp np).protect

end Test

theorem Protected.single [Nontrivial A] {X : A} {c : F} (hc : c ∈ K) (nc : c ≠ 0)
    (e : br (u h) X = u c) : Protected u K h X :=
  ⟨1,by change br (u h) X ∈ _; rw [e]; exact scalar.mk hc,
    fun he => nc (u.injective (e.symm.trans (he.trans (map_zero u).symm)))⟩

theorem Protected.rev {p : A} (hp : Protected u K h p) : Protected (opp u) K h (op p) := by
  obtain ⟨n,hc,ne⟩ := hp
  refine ⟨n,?_,?_⟩
  · rw [opp_apply,cut_op,scalar.opp_eq]
    exact (scalar u K).op.mul_mem ((scalar u K).op.pow_mem
      ((scalar u K).op.neg_mem (scalar u K).op.one_mem) _) hc
  · rw [opp_apply,cut_op]
    intro e
    have aux (l : ℕ) (x : Aᵐᵒᵖ) : (-1:Aᵐᵒᵖ)^l * x = 0 → x = 0 := by
      induction l with
      | zero => simp
      | succ l ih => rw [pow_succ',mul_assoc,neg_one_mul,neg_eq_zero]; exact ih
    exact ne (op_injective (aux _ _ e))

end RingResearch.Infinite
