module

public import RingResearch.ACSetup
public import Mathlib.Tactic.NoncommRing

@[expose] public section


/-!
# Degree by repeated commutation

We use [x,h] = xh - hx. A single cut detects a highest coefficient,
without a choice of a normal form or a basis.
-/

namespace RingResearch.Infinite
open MulOpposite

variable {A : Type} [Ring A]

def br (h : A) : A →+ A := AddMonoidHom.mulRight h - AddMonoidHom.mulLeft h

theorem br_eq (h x : A) : br h x = x*h - h*x := rfl

theorem br_zero {h x : A} : br h x = 0 ↔ x*h = h*x := sub_eq_zero

theorem br_flip (h x : A) : br h x = -br x h := (neg_sub _ _).symm

theorem br_prod (h x y : A) : br h (x*y) = br h x * y + x * br h y := by
  simp only [br_eq]; noncomm_ring

theorem br_mem {T : Subring A} {h x} (hh : h ∈ T) (hx : x ∈ T) :
    br h x ∈ T := T.sub_mem (T.mul_mem hx hh) (T.mul_mem hh hx)

theorem br_comm {h t : A} (h₁ : br t h = 0) (x : A) :
    br t (br h x) = br h (br t x) := by
  rw [br_eq h,map_sub,br_prod,br_prod,h₁,mul_zero,zero_mul,add_zero,zero_add,br_eq h]

def cut (h : A) : ℕ → A →+ A
  | 0 => AddMonoidHom.id A
  | n+1 => (br h).comp (cut h n)

@[simp] theorem cut_zero (h x : A) : cut h 0 x = x := rfl

theorem cut_succ (h : A) (n) (x) : cut h (n+1) x = br h (cut h n x) := rfl

theorem cut_br (h : A) (n) (x) : cut h n (br h x) = cut h (n+1) x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cut_succ,ih]; rfl

theorem cut_mem {T : Subring A} {h x} (hh : h ∈ T) (hx : x ∈ T) (n) :
    cut h n x ∈ T := by
  induction n with
  | zero => exact hx
  | succ n ih => exact br_mem hh ih

theorem cut_after {h x : A} {n m : ℕ} (hx : cut h n x = 0) (le : n ≤ m) :
    cut h m x = 0 := by
  induction le with
  | refl => exact hx
  | step _ ih => rw [cut_succ,ih,map_zero]

theorem cut_l {h a : A} (ha : br h a = 0) (x : A) (n) :
    cut h n (a*x) = a * cut h n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cut_succ,ih,br_prod,ha,zero_mul,zero_add]; rfl

theorem cut_r {h a : A} (ha : br h a = 0) (x : A) (n) :
    cut h n (x*a) = cut h n x * a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cut_succ,ih,br_prod,ha,mul_zero,add_zero]; rfl

theorem cut_top {h x y : A} (n m : ℕ)
    (hx : cut h (n+1) x = 0) (hy : cut h (m+1) y = 0) :
    cut h (n+m) (x*y) = (n+m).choose n • (cut h n x * cut h m y) := by
  induction n generalizing m x y with
  | zero => simp [cut_l (show br h x = 0 from hx)]
  | succ n ih =>
    induction m generalizing y with
    | zero => simp [cut_r (show br h y = 0 from hy)]
    | succ m im =>
      have hx' : cut h (n+1) (br h x) = 0 := by rw [cut_br,hx]
      have hy' : cut h (m+1) (br h y) = 0 := by rw [cut_br,hy]
      have hl := ih (m+1) hx' hy
      have hr := im hy'
      rw [cut_br] at hl hr
      rw [show n+1+(m+1) = n+1+m+1 by omega, ← cut_br,br_prod,map_add,hr,
        show n+1+m = n+(m+1) by omega,hl,Nat.choose_succ_succ,add_nsmul]

theorem cut_over {h x y : A} {n m : ℕ}
    (hx : cut h (n+1) x = 0) (hy : cut h (m+1) y = 0) :
    cut h (n+m+1) (x*y) = 0 := by
  rw [cut_succ,cut_top n m hx hy,map_nsmul,br_prod,← cut_succ,← cut_succ,hx,hy]
  simp

def FiniteOrder (h x : A) := ∃ n : ℕ, cut h (n+1) x = 0

theorem FiniteOrder.of_zero {h x : A} (e : br h x = 0) : FiniteOrder h x := ⟨0,e⟩

theorem FiniteOrder.mul {h x y : A} (hx : FiniteOrder h x) (hy : FiniteOrder h y) :
    FiniteOrder h (x*y) := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨m,hm⟩ := hy
  exact ⟨_,cut_over hn hm⟩

theorem FiniteOrder.add {h x y : A} (hx : FiniteOrder h x) (hy : FiniteOrder h y) :
    FiniteOrder h (x+y) := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨m,hm⟩ := hy
  refine ⟨n+m,?_⟩
  rw [map_add,cut_after hn (show n+1 ≤ n+m+1 by omega),
    cut_after hm (show m+1 ≤ n+m+1 by omega),add_zero]

theorem FiniteOrder.neg {h x : A} (hx : FiniteOrder h x) : FiniteOrder h (-x) := by
  obtain ⟨n,hn⟩ := hx
  exact ⟨n,by rw [map_neg,hn,neg_zero]⟩

theorem FiniteOrder.top {h x : A} (hx : FiniteOrder h x) (nz : x ≠ 0) :
    ∃ n : ℕ, cut h n x ≠ 0 ∧ cut h (n+1) x = 0 := by
  obtain ⟨n,hn⟩ := hx
  induction n with
  | zero => exact ⟨0,nz,hn⟩
  | succ n ih =>
    by_cases he : cut h (n+1) x = 0
    · exact ih he
    · exact ⟨n+1,he,hn⟩

def Rational (T : Subring A) : Prop := ∀ n : ℕ, n ≠ 0 → ∃ c ∈ T, (n : A)*c = 1

theorem Rational.inc {T U : Subring A} (h : Rational T) (le : T ≤ U) : Rational U := by
  intro n hn
  obtain ⟨c,hc,e⟩ := h n hn
  exact ⟨c,le hc,e⟩

theorem Rational.op {T : Subring A} (h : Rational T) : Rational T.op := by
  intro n hn
  obtain ⟨c,hc,e⟩ := h n hn
  refine ⟨MulOpposite.op c,hc,unop_injective ?_⟩
  rw [unop_mul,unop_op,unop_natCast,← (Nat.cast_commute n c).eq,e,unop_one]

theorem Rational.unit {T : Subring A} (h : Rational T) {n : ℕ} (hn : n ≠ 0) :
    ∃ c ∈ T, ∀ x : A, (n • x)*c = x := by
  obtain ⟨c,hc,e⟩ := h n hn
  exact ⟨c,hc,fun x => by rw [nsmul_eq_mul,(Nat.cast_commute n x).eq,mul_assoc,e,mul_one]⟩

theorem Rational.cancel {T : Subring A} (h : Rational T) {n : ℕ} (hn : n ≠ 0)
    {x y : A} (he : n • x = n • y) : x = y := by
  obtain ⟨c,_,ec⟩ := h.unit hn
  exact (ec x).symm.trans ((congrArg (· * c) he).trans (ec y))

theorem Rational.mem {T : Subring A} (h : Rational T) {V : AddSubgroup A}
    (cv : ClosedR T V) {n : ℕ} (hn : n ≠ 0) {x : A} (hx : n • x ∈ V) : x ∈ V := by
  obtain ⟨c,hc,ec⟩ := h.unit hn
  exact ec x ▸ cv hx hc

end RingResearch.Infinite
