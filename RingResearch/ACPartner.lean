module

public import RingResearch.ACBoth

@[expose] public section


/-!
# Constants and the conjugated subring
-/

noncomputable section
namespace RingResearch.Infinite
open MulOpposite

variable {A : Type} [Ring A]

theorem regular_swap {D T B : Subring A} {X : A} (dd : Regular D) (bt : B ≤ T)
    (xt : X ∈ T) (nz : X ≠ 0) (cl : Clean T)
    (dh : ∀ d ∈ D, ∃ b ∈ B, X*d = b*X)
    (bh : ∀ b ∈ B, ∃ d ∈ D, X*d = b*X) : Regular B := by
  intro f mf w
  let g (n : ℕ) := D.toAddSubgroup ⊓
    ((f n).map (AddMonoidHom.mulRight X)).comap (AddMonoidHom.mulLeft X)
  have mg : Monotone g := fun _ _ h =>
    inf_le_inf le_rfl (AddSubgroup.comap_mono (AddSubgroup.map_mono (mf h)))
  have rule {n d} : d ∈ g n ↔ d ∈ D ∧ ∃ b ∈ f n, b * X = X * d := Iff.rfl
  have wg (i) : InWindow D ⊥ D.toAddSubgroup (g i) := by
    refine ⟨bot_le,inf_le_left,?_⟩
    intro x hx y hy
    obtain ⟨dx,b,hb,he⟩ := rule.mp hx
    obtain ⟨a,ha,eq⟩ := dh _ hy
    apply rule.mpr
    exact ⟨D.mul_mem dx hy,b*a,(w i).2.2 hb ha,by rw [mul_assoc,← eq,← mul_assoc,he,mul_assoc]⟩
  obtain ⟨n,hn⟩ := dd g mg wg
  refine ⟨n,fun m hm => le_antisymm (mf hm) ?_⟩
  intro x hx
  have xb := (w m).2.1 hx
  obtain ⟨d,hd,he⟩ := bh _ xb
  have hd' : d ∈ g n := by rw [hn m hm]; exact rule.mpr ⟨hd,x,hx,he.symm⟩
  obtain ⟨_,b,hb,he'⟩ := rule.mp hd'
  rwa [← cl.right_cancel (bt ((w n).2.1 hb)) (bt xb) xt nz (he'.trans he)]

namespace Tower
variable (r : Tower A)

/-- The conjugate of D i inside D (i+1). -/
def conjugate (i : ℕ) : Subring A where
  carrier := {a | a ∈ r.D (i+1) ∧ ∃ d ∈ r.D i, d*r.X i = r.X i*a}
  zero_mem' := ⟨(r.D _).zero_mem,0,(r.D _).zero_mem,by simp⟩
  one_mem' := ⟨(r.D _).one_mem,1,(r.D _).one_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨hx,d,hd,dx⟩ ⟨hy,e,he,ey⟩
    exact ⟨(r.D _).add_mem hx hy,d+e,(r.D _).add_mem hd he,by rw [add_mul,dx,ey,mul_add]⟩
  neg_mem' := by
    rintro x ⟨hx,d,hd,dx⟩
    exact ⟨(r.D _).neg_mem hx,-d,(r.D _).neg_mem hd,by rw [neg_mul,dx,mul_neg]⟩
  mul_mem' := by
    rintro x y ⟨hx,d,hd,dx⟩ ⟨hy,e,he,ey⟩
    exact ⟨(r.D _).mul_mem hx hy,d*e,(r.D _).mul_mem hd he,
      by rw [mul_assoc,ey,← mul_assoc,dx,mul_assoc]⟩

theorem lift_in {i d} (hd : d ∈ r.D i) : r.lift i d ∈ r.conjugate i :=
  ⟨(r.lifted hd).1,d,hd,(r.lifted hd).2⟩

theorem partner (i) :
    Stair.Partner (r.S (i+1)).op (r.S i).op (r.D i).op (r.conjugate i).op (op (r.X i)) := by
  have bt : (r.conjugate i).op ≤ (r.D (i+1)).op := fun _ h => h.1
  have od (d : Aᵐᵒᵖ) (hd : d ∈ (r.D i).op) :
      ∃ b ∈ (r.conjugate i).op, op (r.X i)*d = b*op (r.X i) :=
    ⟨op (r.lift i d.unop),r.lift_in hd,congrArg op (r.lifted hd).2⟩
  have ob (b : Aᵐᵒᵖ) (hb : b ∈ (r.conjugate i).op) :
      ∃ d ∈ (r.D i).op, op (r.X i)*d = b*op (r.X i) := by
    obtain ⟨d,hd,he⟩ := hb.2
    exact ⟨op d,hd,congrArg op he⟩
  refine ⟨regular_swap (r.rev i) bt (r.xin i) (fun h => r.xne i (op_injective h))
    (r.clean _).op od ob,bt.trans (Subring.op_le_op_iff.mpr (r.ds _)),?_,?_,od,?_⟩
  · intro z hz
    obtain ⟨d,hd,t,ht,he⟩ := r.dec i (show z.unop ∈ r.S i from hz)
    exact ⟨op d,hd,op t,ht,congrArg op he⟩
  · exact fun t ht => r.tail i (show t.unop ∈ r.S (i+1) from ht)
  · intro b hb
    obtain ⟨d,hd,he⟩ := ob b hb
    exact ⟨d,hd,he.symm⟩

structure Local : Prop where
  direct : r.direct.Tests
  reverse : r.reverse.Tests
  firstR : ∀ i, r.direct.FirstKernel i (r.D i)
  firstL : ∀ i, r.reverse.FirstKernel i (r.conjugate i).op

theorem noether_right (h : r.Local) : IsNoetherianRing (r.S 0)ᵐᵒᵖ :=
  rightRing (r.direct.ordinary h.direct h.firstR (fun i _ hz => r.tail i hz))

theorem noether_left (h : r.Local) : IsNoetherianRing (r.S 0) :=
  leftRing (r.reverse.reversed h.reverse (fun i => ⟨_,h.firstL i,r.partner i⟩))

end Tower
end RingResearch.Infinite
