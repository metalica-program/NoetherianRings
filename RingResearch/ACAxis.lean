module

public import RingResearch.ACTangent

@[expose] public section


/-!
# One-stage criterion

Each older operator has a nonzero component along a fixed scalar h, and
acts on the new variables by that same scalar multiple of a common motion.
-/

namespace RingResearch.Infinite

variable {A F : Type} [Ring A] [Field F] {u : F →+* A} {K L W : Subfield F}
  {B E : Subring A} {T C Z z : A} {h c : F} {r : Chart u K L T B E} {j : Jets K L}

structure Parallel (r : Chart u K L T B E) (j : Jets K L) (W : Subfield F)
    (h : F) (d : F → F) (Z : A) (c : F) : Prop extends Motion r j Z c where
  eval : br (u h) Z = u c
  base : Guards (scalar u K) Z
  whole : Guards (scalar u L) Z
  fresh : ∀ f ∈ W, br (u f) Z = u c * u (d f)

structure Setting (r : Chart u K L T B E) (j : Jets K L) (W : Subfield F)
    (h : F) (d : F → F) : Prop where
  hk : h ∈ K
  gw : j.g 0 ∈ W
  dw : ∀ f ∈ W, d f ∈ W
  finite : ∀ z ∈ E, FiniteOrder (u h) z
  level : ∀ n, Mixed K W (j.S n)
  total : Mixed K W L
  gen : ∀ R : Subring A, scalar u L ≤ R → T ∈ R →
    (∀ z b, Parallel r j W h d z b → z ∈ R) → E ≤ R

def Protected (u : F →+* A) (K : Subfield F) (h : F) (q : A) :=
  ∃ n, cut (u h) n q ∈ scalar u K ∧ cut (u h) n q ≠ 0

namespace Parallel
variable {d : F → F} (p : Parallel r j W h d Z c)
include p

theorem normalize (s : Setting r j W h d) :
    ∃ C, Axis r j W h C ∧ ∀ f ∈ W, br (u f) C = u (d f) := by
  let C := u c⁻¹ * Z
  have inv : u c⁻¹*u c = 1 := by rw [← map_mul,inv_mul_cancel₀ p.nz,map_one]
  have hc := K.inv_mem p.coeff
  have cb : C ∈ B := B.mul_mem (r.frame.kb (scalar.mk hc)) p.old
  have eq : br (u h) C = 1 := by
    unfold C
    rw [br_prod,scalar.br,zero_mul,zero_add,p.eval,inv]
  have dw (f) (hf : f ∈ W) : br (u f) C = u (d f) := by
    unfold C
    rw [br_prod,scalar.br,zero_mul,zero_add,p.fresh _ hf,← mul_assoc,inv,one_mul]
  refine ⟨C,⟨s.hk,s.gw,cb,⟨r.field (scalar.mk (j.kl s.hk)),r.sub cb,eq,s.finite,
    r.slice.rat⟩,?_,p.base.scale hc,p.whole.scale (j.kl hc),?_,s.level,s.total⟩,dw⟩
  · unfold C
    rw [br_mul,br_zero.mpr (r.kt _ hc).symm,zero_mul,zero_add,br_eq,p.move,
      add_sub_cancel_left,← mul_assoc,← mul_assoc,inv,one_mul]
  · apply Guards.of_field
    intro f hf
    rw [dw f hf]; exact scalar.mk (s.dw _ hf)

theorem adjust (a : Axis r j W h C) (eq : ∀ f ∈ W, br (u f) C = u (d f)) :
    Tangent r W h (Z - u c*C) where
  old := B.sub_mem p.old (B.mul_mem (r.frame.kb (scalar.mk p.coeff)) a.old)
  null := by rw [map_sub,p.eval,br_prod,scalar.br,zero_mul,zero_add,a.slice.one,mul_one,sub_self]
  vert := by
    rw [br_sub,br_mul,br_zero.mpr (r.kt _ p.coeff).symm,zero_mul,zero_add,a.vert,
      br_eq,p.move,add_sub_cancel_left,mul_assoc,sub_self]
  guard := p.base.sub (a.base.scale p.coeff)
  pure := by
    intro y hy
    obtain ⟨f,hf,rfl⟩ := scalar_in.mp hy
    rw [br_flip,map_sub,p.fresh _ hf,br_prod,scalar.br,zero_mul,zero_add,eq _ hf,
      sub_self,neg_zero]

theorem bound (s : Setting r j W h d) (t : Track r j) (reg : Regular E)
    {q} (hq : q ∈ B) (hp : Protected u K h q)
    (V : AddSubgroup A) (cv : ClosedR E V) (hv : q ∈ V) :
    ∃ n, Defined u L (j.S n) T B E V := by
  obtain ⟨C,a,eq⟩ := p.normalize s
  have gen : Generated E (side r W h) C := by
    intro R le hc
    have l := (side.field r W h).trans le
    apply s.gen _ l (le (side.vert _ _ _))
    intro y b py
    have hh := le (side.old (py.adjust a eq))
    simpa using R.add_mem hh (R.mul_mem (l (scalar.mk (j.kl py.coeff))) hc)
  have e := a.slice.coefficients a.sub gen (fun _ hz => (a.invariant hz).2)
  obtain ⟨n,hn,ne⟩ := hp
  obtain ⟨b,hb,eb⟩ := scalar.inverse hn ne
  have ht : b ∈ central E (u h) :=
    ⟨r.field (scalar.le j.kl hb),scalar.com (scalar.mk s.hk) hb⟩
  apply r.bounded j hq cv hv (a.slice.finite_quotient reg ht eb)
  intro i
  rw [e]
  exact a.action_side t cv i

theorem classify [Nontrivial A] [CharZero F]
    (s : Setting r j W h d) (t : Track r j) (reg : Regular E)
    {q} (hq : q ∈ B) (hp : Protected u K h q)
    {i : ℕ} {Y : ℕ → A} (all : ∀ k < i, ∃ z b, Parallel r j W h d z b ∧
      Y k = z + u b * u (j.g 0)) : Classification B E T i Y q := by
  refine t.classify p.toMotion ?_ (p.bound s t reg hq hp)
  intro k hk
  obtain ⟨z,b,pz,e⟩ := all k hk
  exact ⟨z,b,pz.toMotion,e⟩

end Parallel
end RingResearch.Infinite
