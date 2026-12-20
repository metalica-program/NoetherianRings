module

public import RingResearch.ACConclusion

@[expose] public section


/-!
# The right and opposite towers, including the conjugated coefficient ring
-/

noncomputable section
namespace RingResearch.Infinite
open MulOpposite

variable {A : Type} [Ring A]

theorem Clean.right_cancel {T : Subring A} (cl : Clean T) {x y z}
    (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T) (nz : z ≠ 0) (h : x*z = y*z) : x = y := by
  apply sub_eq_zero.mp
  exact (cl (T.sub_mem hx hy) hz (by rw [sub_mul,h,sub_self])).resolve_right nz

theorem Clean.left_cancel {T : Subring A} (cl : Clean T) {x y z}
    (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T) (nz : z ≠ 0) (h : z*x = z*y) : x = y := by
  apply sub_eq_zero.mp
  exact (cl hz (T.sub_mem hx hy) (by rw [mul_sub,h,sub_self])).resolve_left nz

namespace Tower
variable (r : Tower A)

def direct : Stair A where
  D := r.D
  S := r.S
  X := r.X
  push i := AddMonoidHom.mulRight (r.X i)
  put _ := AddMonoidHom.id A
  chi i _ := r.X i
  reg := r.reg
  ds := r.ds
  dn i := r.inc (Nat.le_succ i)
  sn := r.sn
  xin := r.xin
  stage i z hz := by
    change 1 * r.X i * z ∈ r.S i
    rw [one_mul]
    exact r.tail _ hz
  dec i z hz := by
    obtain ⟨a,ha,b,hb,he⟩ := r.dec _ hz
    exact ⟨a,ha,b,hb,by change a + 1*r.X i*b = z; rwa [one_mul]⟩
  bounded i z hz := by obtain ⟨n,hn⟩ := hz; exact ⟨n,r.bounded hn⟩
  finite_dec i k z hz hd := by
    obtain ⟨a,ha,b,hb,hb',he⟩ := r.dec_bound hz hd
    exact ⟨a,ha,b,hb,hb',by change a + 1*r.X i*b = z; rwa [one_mul]⟩
  advance i := by change 1 * r.X i ∈ _; rw [one_mul]; exact r.xin i
  mult i a b := mul_assoc _ _ _
  normal i d hd := by
    obtain ⟨c,hc,he⟩ := r.normal i d hd
    exact ⟨c,hc,by change d*r.X i = 1*r.X i*c; rwa [one_mul]⟩
  factor i a b := by
    change a*r.X i*b = a*(1*r.X i*b)
    rw [one_mul,mul_assoc]
  back _ _ := rfl
  first _ := rfl
  cin a i h := r.inc h (r.xin a)
  move _ _ _ _ := rfl

open Classical in
def lift (i) (d : A) := if h : d ∈ r.D i then (r.normal i d h).choose else 0

theorem lifted {i d} (hd : d ∈ r.D i) :
    r.lift i d ∈ r.D (i+1) ∧ d * r.X i = r.X i * r.lift i d := by
  rw [lift,dite_eq_left hd]
  exact (r.normal _ _ hd).choose_spec

def bend (a : ℕ) : ℕ → A
  | 0 => 0
  | i+1 => if a = i then r.X a else r.lift i (bend a i)

theorem bend_in (a i) (h : a < i) : r.bend a i ∈ r.D i := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [bend]
    split
    · next he => subst i; exact r.xin _
    · exact (r.lifted (ih (by omega))).1

theorem bend_mul (a i) (h : a < i) :
    r.bend a i * r.X i = r.X i * r.bend a (i+1) := by
  rw [bend,ite_eq_right h.ne]
  exact (r.lifted (r.bend_in _ _ h)).2

def reverse : Stair Aᵐᵒᵖ where
  D i := (r.D i).op
  S i := (r.S i).op
  X i := op (r.X i)
  push _ := AddMonoidHom.id _
  put i := AddMonoidHom.mulRight (op (r.X i))
  chi i j := op (r.bend i j)
  reg := r.rev
  ds i := Subring.op_le_op_iff.mpr (r.ds i)
  dn i := Subring.op_le_op_iff.mpr (r.inc (Nat.le_succ i))
  sn i := Subring.op_le_op_iff.mpr (r.sn i)
  xin i := r.xin _
  stage i z hz := by
    change 1 * z * op (r.X i) ∈ _
    rw [one_mul]
    exact r.tail _ (show z.unop ∈ r.S (i+1) from hz)
  dec i z hz := by
    obtain ⟨a,ha,b,hb,he⟩ := r.dec i (show z.unop ∈ r.S i from hz)
    refine ⟨op a,ha,op b,hb,?_⟩
    change op a + 1 * op b * op (r.X i) = z
    rw [one_mul,← op_mul,← op_add,he,op_unop]
  bounded i z hz := by
    obtain ⟨n,hn⟩ := (show z.unop ∈ r.S i from hz)
    exact ⟨n,r.bounded hn⟩
  finite_dec i k z hz hd := by
    obtain ⟨a,ha,b,hb,hb',he⟩ := r.dec_bound (k := k) (show z.unop ∈ r.S i from hz) hd
    refine ⟨op a,ha,op b,hb,hb',?_⟩
    change op a + 1 * op b * op (r.X i) = z
    rw [one_mul,← op_mul,← op_add,he,op_unop]
  advance i := (r.D _).op.one_mem
  mult _ _ _ := rfl
  normal i d hd := ⟨d,r.inc (Nat.le_succ i) (show d.unop ∈ r.D i from hd),(one_mul _).symm⟩
  factor i a b := by
    change a*b*op (r.X i) = a*(1*b*op (r.X i))
    rw [one_mul,mul_assoc]
  back _ _ := rfl
  first i := by rw [bend,ite_eq_left rfl]
  cin a i h := r.bend_in a i h
  move a i h z := by
    change z*op (r.X i)*op (r.bend a i) = z*op (r.bend a (i+1))*op (r.X i)
    rw [mul_assoc,← op_mul,r.bend_mul a i h,op_mul,mul_assoc]

end Tower
end RingResearch.Infinite
