module

public import RingResearch.ACMotions

@[expose] public section


/-!
# Both local classifications and transport of the test
-/

noncomputable section
namespace RingResearch.Infinite.Family
open MulOpposite
variable {A F : Type} [Ring A] [Field F] [Nontrivial A] [CharZero F] (p : Family A F)

theorem right_setting (n) :
    Setting (p.shifted n) (p.jet n) (p.W n) (p.h n) (p.delta n) where
  hk := p.hm n
  gw := p.origin n
  dw := p.stable n
  finite _ hz := p.finite (n+1) 0 (p.h n) hz
  level := p.pure_level n
  total := p.pure_total n
  gen R le ht hz := by
    apply p.seg_le le
    intro i _ hi
    by_cases e : i = n
    · rwa [e]
    have h : i < n := by omega
    simpa only [Z,sub_add_cancel] using R.add_mem (hz _ _ (p.right_motion h)) (le (p.cp h))

theorem left_setting (n) :
    Setting (p.reversed n) (p.jet n) (p.W n) (p.h n) (p.delta n) where
  hk := p.hm n
  gw := p.origin n
  dw := p.stable n
  finite z hz := by
    obtain ⟨m,hm⟩ := (show FiniteOrder (p.u (p.h n)) z.unop from
      p.finite (n+1) 0 (p.h n) hz)
    exact ⟨m,by rw [opp_apply,← op_unop z,cut_op,hm,op_zero,mul_zero]⟩
  level := p.pure_level n
  total := p.pure_total n
  gen R le ht hz := by
    rw [scalar.opp_eq] at le
    have lt : p.k (n+1) ≤ R.unop := fun _ h => le h
    suffices key : p.D (n+1) ≤ R.unop from fun _ h => key h
    apply p.seg_le lt
    intro i _ hi
    by_cases e : i = n
    · subst i; exact R.neg_mem_iff.mp ht
    have h : i < n := by omega
    obtain ⟨w,hw,he⟩ := p.bend_form h
    have hh : p.tower.bend i n ∈ R.unop := hz _ _ (p.left_motion h)
    rw [he] at hh
    simpa using R.unop.sub_mem hh (lt (p.ki (Nat.le_succ n) hw))

theorem transport_test {i n} (le : i ≤ n) {q} (hq : q ∈ p.D i)
    (hp : Protected p.u (p.K n) (p.h n) q) :
    Protected p.u (p.K n) (p.h n) (p.tower.lift i q) := by
  have h := p.tower.lifted (i := i) hq
  have qb : p.tower.lift i q ∈ p.D (n+1) := p.mono (Nat.succ_le_succ le) h.1
  have top : br (p.u (p.h n)) (p.X i) ∈ p.k n := by
    rw [p.on_field]; exact scalar.mk (p.deriv _ _ _ (p.hm n))
  refine hp.move (X := p.X i) h.2 top (p.xne _) ?_ (p.good (n+1)).1 (p.rat _ _)
    ((p.ki (Nat.le_succ n)).trans (p.kd _)) (p.hm n)
    (p.dx (Nat.succ_le_succ le)) qb (p.finite _ _ _ qb)
  intro e a ha
  rcases le.eq_or_lt with eq|lt
  · subst i
    exact br_zero.mpr (p.old le_rfl ha)
  · rw [p.on_field] at e
    exact (p.nz _ _ lt (p.u.injective (e.trans (map_zero p.u).symm))).elim

def safe (n) (q : A) := 0 < n ∧ Protected p.u (p.K n) (p.h n) q

theorem right {n q} (hq : q ∈ p.D n) (hs : p.safe n q) :
    Classification (p.tower.conjugate n) (p.tower.D (n+1)) (p.tower.X n)
      n p.tower.X (p.tower.lift n q) := by
  have b := p.tower.lift_in (i := n) hq
  rw [p.conjugate] at b ⊢
  refine (p.right_motion hs.1).classify (p.right_setting n) (p.right_track n)
    (p.good _).2.1 b (p.transport_test le_rfl hq hs.2) ?_
  intro i hi
  exact ⟨_,_,p.right_motion hi,(sub_add_cancel (p.X i) (p.correction i n)).symm⟩

theorem left {n q} (hq : q ∈ p.D n) (hs : p.safe n q) :
    Classification (p.tower.D n).op (p.tower.D (n+1)).op (op (p.tower.X n))
      n (fun i => op (p.tower.bend i (n+1))) (op q) := by
  have hc : Classification (p.D n).op (p.D (n+1)).op (-op (p.X n))
      n (fun i => op (p.tower.bend i (n+1))) (op q) := by
    refine (p.left_motion hs.1).classify (p.left_setting n) (p.left_track n)
      (p.good _).2.2 hq hs.2.rev ?_
    intro i hi
    refine ⟨_,_,p.left_motion hi,?_⟩
    rw [p.bend_next hi,correction,op_sub,op_mul,opp_apply,opp_apply,map_neg,op_neg,neg_mul,
      ← op_mul,← op_mul,scalar.mul_comm,sub_eq_add_neg]
  have e := hc.neg
  rw [neg_neg] at e
  exact e

theorem checked : p.tower.Check p.safe where
  x j i hi := ⟨by omega,Protected.single (p.deriv j i _ (p.hm i))
    (p.nz j i hi) (p.on_field j _)⟩
  all n _ hq nq i hi := ⟨by omega,p.protect hi _ hq nq⟩
  lift _ _ hi _ hq h := ⟨h.1,p.transport_test hi.le hq h.2⟩
  right _ _ := p.right
  left _ _ := p.left
  firstR := p.firstR
  firstL := p.firstL

include p in
theorem result : Example := p.tower.result p.checked

end RingResearch.Infinite.Family
