module

public import RingResearch.ACLocal

@[expose] public section


/-!
# Local hypotheses in the ambient ring and the final quantifiers
-/

noncomputable section
namespace RingResearch.Infinite

open MulOpposite

def Example : Prop :=
  ∃ (R : Type) (_ : Ring R), IsDomain R ∧ IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ ∧
    ∃ P : ℕ → Ideal R,
      (∀ n, (P n).IsTwoSided ∧ (P n).IsPrime ∧ P n ≠ ⊥) ∧ StrictAnti P ∧
      (∀ x, (∀ n, x ∈ P n) → x = 0) ∧
      (∀ J : Ideal R, J.IsTwoSided → J ≠ ⊥ → ∃ n, P n ≤ J) ∧
      (∀ J : Ideal R, J.IsTwoSided → J ≠ ⊥ →
        ∃ Q : Ideal R, Q.IsTwoSided ∧ Q.IsPrime ∧ ⊥ < Q ∧ Q < J)

namespace Tower

variable {A : Type} [Ring A] (r : Tower A)

theorem direct_shift : r.direct.Shift r.conjugate r.lift where
  toBase _ _ h := r.lift_in h
  onto := by
    intro i b hb
    obtain ⟨d,hd,he⟩ := hb.2
    exact ⟨d,hd,(r.clean _).left_cancel (r.lifted hd).1 hb.1 (r.xin i) (r.xne i)
      ((r.lifted hd).2.symm.trans he)⟩
  image _ _ h := (r.lifted h).1
  move i d hd := by
    change d * r.X i = 1 * r.X i * r.lift i d
    rw [one_mul]; exact (r.lifted hd).2

theorem reverse_shift : r.reverse.Shift (fun i => (r.D i).op) (fun _ x => x) where
  toBase _ _ h := h
  onto _ b h := ⟨b,h,rfl⟩
  image i _ h := r.reverse.dn i h
  move _ _ _ := (one_mul _).symm

structure Check (safe : ℕ → A → Prop) : Prop where
  x : ∀ j i, j < i → safe i (r.X j)
  all : ∀ n, ∀ p ∈ r.D n, p ≠ 0 → ∀ i, n < i → safe i p
  lift : ∀ j i, j < i → ∀ q ∈ r.D j, safe i q → safe i (r.lift j q)
  right : ∀ i, ∀ q ∈ r.D i, safe i q →
    Classification (r.conjugate i) (r.D (i+1)) (r.X i) i r.X (r.lift i q)
  left : ∀ i, ∀ q ∈ r.D i, safe i q →
    Classification (r.D i).op (r.D (i+1)).op (op (r.X i)) i
      (fun j => op (r.bend j (i+1))) (op q)
  firstR : ∀ i, r.direct.FirstKernel i (r.D i)
  firstL : ∀ i, r.reverse.FirstKernel i (r.conjugate i).op

theorem local_of_check {safe} (h : r.Check safe) : r.Local where
  direct := r.direct_shift.tests safe h.right h.lift h.x h.all
  reverse := r.reverse_shift.tests (fun i x => safe i x.unop)
    (fun i q hq hs => h.left i q.unop hq hs) (fun _ _ _ _ _ e => e) h.x
    (fun n p hp nz => h.all n p.unop hp (fun e => nz (unop_injective e)))
  firstR := h.firstR
  firstL := h.firstL

include r in
theorem result {safe} (h : r.Check safe) : Example := by
  have hh := r.local_of_check h
  exact ⟨r.S 0,inferInstance,r.domain,r.noether_left hh,r.noether_right hh,r.prime,
    fun i => ⟨r.two i,r.completely_prime i,r.nonzero i⟩,
    strictAnti_nat_of_succ_lt r.descending,r.vanishes,fun J _ nj => r.below J nj,
    fun J _ nj => r.no_smallest J nj⟩

end Tower
end RingResearch.Infinite
