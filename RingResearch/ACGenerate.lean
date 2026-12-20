module

public import RingResearch.ACLead

@[expose] public section


/-!
# Generation and coefficient subrings
-/

namespace RingResearch.Infinite
open MulOpposite

variable {A : Type} [Ring A]

def action (V : AddSubgroup A) : Subring A where
  carrier := {a | ∀ z ∈ V, z*a ∈ V}
  zero_mem' := by simp
  one_mem' := fun z hz => by simpa
  add_mem' := fun ha hb z hz => by rw [mul_add]; exact V.add_mem (ha z hz) (hb z hz)
  neg_mem' := fun ha z hz => by rw [mul_neg]; exact V.neg_mem (ha z hz)
  mul_mem' := fun ha hb z hz => by rw [← mul_assoc]; exact hb _ (ha _ hz)

theorem action_le {T : Subring A} {V : AddSubgroup A} : T ≤ action V ↔ ClosedR T V :=
  ⟨fun h _ hx _ hy => h hy _ hx,fun h _ hy _ hx => h hx hy⟩

def finiteOperators (t : A) : Subring A where
  carrier := {a | FiniteOrder t a}
  zero_mem' := FiniteOrder.of_zero (map_zero _)
  one_mem' := FiniteOrder.of_zero (br_zero.mpr (by simp))
  add_mem' := FiniteOrder.add
  neg_mem' := FiniteOrder.neg
  mul_mem' := FiniteOrder.mul

def stable (S : Subring A) (x : A) : Subring A where
  carrier := {y | y ∈ S ∧ br x y ∈ S}
  zero_mem' := ⟨S.zero_mem,by rw [map_zero]; exact S.zero_mem⟩
  one_mem' := ⟨S.one_mem,by rw [br_eq,one_mul,mul_one,sub_self]; exact S.zero_mem⟩
  add_mem' := fun ha hb => ⟨S.add_mem ha.1 hb.1,by rw [map_add]; exact S.add_mem ha.2 hb.2⟩
  neg_mem' := fun ha => ⟨S.neg_mem ha.1,by rw [map_neg]; exact S.neg_mem ha.2⟩
  mul_mem' := fun ha hb => ⟨S.mul_mem ha.1 hb.1,by
    rw [br_prod]
    exact S.add_mem (S.mul_mem ha.2 hb.1) (S.mul_mem ha.1 hb.2)⟩

def Generated (T : Subring A) (S : Subring A) (x : A) :=
  ∀ V : Subring A, S ≤ V → x ∈ V → T ≤ V

namespace Slice
variable {T S : Subring A} {t x : A} (s : Slice T t x)
include s

theorem coefficients (le : S ≤ central T t) (gen : Generated T S x)
    (st : ∀ a ∈ S, br x a ∈ S) : central T t = S := by
  let V := S.toAddSubgroup ⊔ principal x T
  have cv : ClosedR S V :=
    (closed_self S).join ((closed_princ T x).smaller (le.trans (central_le T t)))
  have xv : x ∈ action V := by
    intro z hz
    obtain ⟨a,ha,w,hw,rfl⟩ := AddSubgroup.mem_sup.mp hz
    have p : x*a ∈ principal x T := in_principal.mpr ⟨a,(le ha).1,rfl⟩
    rw [add_mul]
    exact AddSubgroup.mem_sup.mpr ⟨_,st a ha,_,(principal x T).add_mem p
      (closed_princ T x hw s.xin),by rw [br_eq,← add_assoc,sub_add_cancel]⟩
  have tv : ClosedR T V := action_le.mp (gen (action V) (action_le.mpr cv) xv)
  refine le_antisymm ?_ le
  intro b hb
  have h1 : (1:A) ∈ V := le_sup_left (a := S.toAddSubgroup) (b := principal x T) S.one_mem
  have hv : b ∈ V := by simpa using tv h1 hb.1
  obtain ⟨a,ha,w,hw,rfl⟩ := AddSubgroup.mem_sup.mp hv
  obtain ⟨z,hz,rfl⟩ := in_principal.mp hw
  have he := hb.2
  rw [map_add,(le ha).2,zero_add] at he
  rw [s.disjoint' hz he,mul_zero,add_zero]
  exact ha

omit s in
theorem central_op : central T.op (-op t) = (central T t).op := by
  ext b
  rw [← op_unop b,central_iff]
  change op _ ∈ T.op ∧ cut (-op t) 1 (op b.unop) = 0 ↔ b.unop ∈ T ∧ cut t 1 b.unop = 0
  rw [cut_op_neg,op_eq_zero_iff]
  rfl

theorem both (hc : Clean (central T t)) (hr : Regular (central T t))
    (ho : Regular (central T t).op) : Clean T ∧ Regular T ∧ Regular T.op :=
  ⟨s.clean hc,s.ascend hr,s.rev.ascend (by rw [central_op]; exact ho)⟩

end Slice
end RingResearch.Infinite
