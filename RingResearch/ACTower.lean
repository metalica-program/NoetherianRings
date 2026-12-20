module

public import RingResearch.ACDescent
public import Mathlib.Algebra.Ring.Subring.MulOpposite

@[expose] public section


/-!
# Building the infinite ring inside a common ambient operator ring
-/

namespace RingResearch.Infinite
open MulOpposite

variable {A : Type} [Ring A]

def Clean (T : Subring A) : Prop :=
  ∀ ⦃a⦄, a ∈ T → ∀ ⦃b⦄, b ∈ T → a*b = 0 → a = 0 ∨ b = 0

def Simple (T : Subring A) : Prop :=
  ∀ U : AddSubgroup A, ClosedR T U → (∀ x ∈ T, ∀ y ∈ U, x*y ∈ U) →
    ∀ z ∈ U, z ∈ T → z ≠ 0 → (1 : A) ∈ U

theorem Clean.prod {T : Subring A} (h : Clean T) {x y : A} (hx : x ∈ T) (hy : y ∈ T)
    (nx : x ≠ 0) (ny : y ≠ 0) : x*y ≠ 0 := fun he => (h hx hy he).elim nx ny

theorem Clean.op {T : Subring A} (h : Clean T) : Clean T.op := by
  intro a ha b hb he
  have h' : b.unop * a.unop = 0 := congrArg MulOpposite.unop he
  exact (h hb ha h').symm.imp (fun e => unop_injective e) (fun e => unop_injective e)

structure Tower (A : Type) [Ring A] where
  D : ℕ → Subring A
  X : ℕ → A
  inc : Monotone D
  reg : ∀ i, Regular (D i)
  rev : ∀ i, Regular (D i).op
  clean : ∀ i, Clean (D i)
  simple : ∀ i, Simple (D i)
  xin : ∀ i, X i ∈ D (i+1)
  xne : ∀ i, X i ≠ 0
  normal : ∀ i, ∀ d ∈ D i, ∃ e ∈ D (i+1), d * X i = X i * e
  apart : ∀ i, ∀ t ∈ D (i+1), X i * t ∈ D i → X i * t = 0

namespace Tower
variable (r : Tower A)

def Bound (i : ℕ) : ℕ → A → Prop
  | 0, x => x ∈ r.D i
  | n+1, x => ∃ d ∈ r.D i, ∃ t, Bound (i+1) n t ∧ d + r.X i * t = x

theorem base {i n} {x} (h : x ∈ r.D i) : r.Bound i n x := by
  induction n generalizing i x with
  | zero => exact h
  | succ n ih => exact ⟨x,h,0,ih (r.D _).zero_mem,by simp⟩

theorem mono (i) {n m} (h : n ≤ m) {x} (hx : r.Bound i n x) : r.Bound i m x := by
  suffices h₁ : ∀ n i x, r.Bound i n x → r.Bound i (n+1) x by
    induction h with
    | refl => exact hx
    | step _ ih => exact h₁ _ _ _ ih
  intro l
  induction l with
  | zero => exact fun _ _ he => r.base he
  | succ l ih =>
    rintro j y ⟨d,hd,t,ht,rfl⟩
    exact ⟨d,hd,t,ih _ _ ht,rfl⟩

theorem bounded {i n x} (h : r.Bound i n x) : x ∈ r.D (i+n) := by
  induction n generalizing i x with
  | zero => exact h
  | succ n ih =>
    obtain ⟨d,hd,t,ht,rfl⟩ := h
    exact (r.D _).add_mem (r.inc (by omega : i ≤ i+(n+1)) hd)
      ((r.D _).mul_mem (r.inc (by omega : i+1 ≤ i+(n+1)) (r.xin i))
        (r.inc (by omega : i+1+n ≤ i+(n+1)) (ih ht)))

theorem add {i n x y} (h : r.Bound i n x) (k : r.Bound i n y) :
    r.Bound i n (x+y) := by
  induction n generalizing i x y with
  | zero => exact (r.D _).add_mem h k
  | succ n ih =>
    obtain ⟨d,hd,t,ht,rfl⟩ := h
    obtain ⟨e,he,u,hu,rfl⟩ := k
    exact ⟨d+e,(r.D _).add_mem hd he,t+u,ih ht hu,by rw [mul_add,add_add_add_comm]⟩

theorem neg {i n x} (h : r.Bound i n x) : r.Bound i n (-x) := by
  induction n generalizing i x with
  | zero => exact (r.D _).neg_mem h
  | succ n ih =>
    obtain ⟨d,hd,t,ht,rfl⟩ := h
    exact ⟨-d,(r.D _).neg_mem hd,-t,ih ht,by rw [mul_neg,neg_add]⟩

theorem mul {i n x y} (h : r.Bound i n x) (k : r.Bound i n y) :
    r.Bound i n (x*y) := by
  induction n generalizing i x y with
  | zero => exact (r.D _).mul_mem h k
  | succ n ih =>
    obtain ⟨d,hd,t,ht,rfl⟩ := h
    obtain ⟨e,he,u,hu,rfl⟩ := k
    obtain ⟨b,hb,hc⟩ := r.normal i d hd
    have hh := r.add (r.base (n := n) (r.inc (Nat.le_succ i) he)) (ih (r.base (r.xin i)) hu)
    refine ⟨d*e,(r.D _).mul_mem hd he,b*u + t*(e+r.X i*u),r.add (ih (r.base hb) hu) (ih ht hh),?_⟩
    rw [add_mul,mul_add d,← mul_assoc d,hc,mul_assoc,mul_assoc (r.X i) t,
      mul_add (r.X i),add_assoc]

def S (i : ℕ) : Subring A where
  carrier := {x | ∃ n, r.Bound i n x}
  zero_mem' := ⟨0,(r.D i).zero_mem⟩
  one_mem' := ⟨0,(r.D i).one_mem⟩
  add_mem' := by
    rintro x y ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨max n m,r.add (r.mono _ (le_max_left _ _) hn) (r.mono _ (le_max_right _ _) hm)⟩
  neg_mem' := by
    rintro x ⟨n,hn⟩
    exact ⟨n,r.neg hn⟩
  mul_mem' := by
    rintro x y ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨max n m,r.mul (r.mono _ (le_max_left _ _) hn) (r.mono _ (le_max_right _ _) hm)⟩

theorem ds (i) : r.D i ≤ r.S i := fun _ h => ⟨0,h⟩

theorem tail (i) {t} (ht : t ∈ r.S (i+1)) : r.X i * t ∈ r.S i := by
  obtain ⟨n,h⟩ := ht
  exact ⟨n+1,0,(r.D i).zero_mem,t,h,zero_add _⟩

theorem dec (i) {z} (hz : z ∈ r.S i) :
    ∃ d ∈ r.D i, ∃ t ∈ r.S (i+1), d + r.X i * t = z := by
  obtain ⟨n,hn⟩ := hz
  obtain ⟨d,hd,t,ht,rfl⟩ := r.mono _ (Nat.le_succ n) hn
  exact ⟨_,hd,_,⟨n,ht⟩,rfl⟩

theorem sn (i) : r.S i ≤ r.S (i+1) := by
  intro z hz
  obtain ⟨d,hd,t,ht,rfl⟩ := r.dec i hz
  exact (r.S _).add_mem (r.ds _ (r.inc (Nat.le_succ _) hd))
    ((r.S _).mul_mem (r.ds _ (r.xin _)) ht)

theorem cleanS (i) : Clean (r.S i) := by
  rintro a ⟨n,ha⟩ b ⟨m,hb⟩ he
  exact r.clean (i+max n m)
    (r.bounded (r.mono i (le_max_left _ _) ha)) (r.bounded (r.mono i (le_max_right _ _) hb)) he

end Tower
end RingResearch.Infinite
