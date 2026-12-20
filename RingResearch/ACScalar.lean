module

public import RingResearch.ACFunctional
public import Mathlib.Algebra.Field.Subfield.Basic

@[expose] public section


/-!
# A common coefficient field in the ambient ring
-/

namespace RingResearch.Infinite
open MulOpposite

variable {A F : Type} [Ring A] [Field F] {u : F →+* A} {K L : Subfield F}

def scalar (u : F →+* A) (K : Subfield F) : Subring A := K.toSubring.map u

theorem scalar_in {a : A} : a ∈ scalar u K ↔ ∃ f ∈ K, u f = a := Subring.mem_map

theorem scalar.mk {f} (h : f ∈ K) : u f ∈ scalar u K := scalar_in.mpr ⟨_,h,rfl⟩

theorem scalar.le (le : K ≤ L) : scalar u K ≤ scalar u L := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := scalar_in.mp ha
  exact scalar.mk (le hb)

theorem scalar.mul_comm (u : F →+* A) (f g) : u f * u g = u g * u f := by
  rw [← map_mul,← map_mul,_root_.mul_comm f g]

theorem scalar.br (u : F →+* A) (f g) : br (u f) (u g) = 0 :=
  br_zero.mpr (scalar.mul_comm _ _ _)

theorem scalar.com {a b} (ha : a ∈ scalar u K) (hb : b ∈ scalar u L) :
    Infinite.br a b = 0 := by
  obtain ⟨f,_,rfl⟩ := scalar_in.mp ha
  obtain ⟨g,_,rfl⟩ := scalar_in.mp hb
  exact scalar.br u f g

def opp (u : F →+* A) : F →+* Aᵐᵒᵖ := u.toOpposite (fun f g => scalar.mul_comm u f g)

theorem opp_apply (u : F →+* A) (f) : opp u f = op (u f) := rfl

theorem scalar.opp_eq (u : F →+* A) (K) : scalar (opp u) K = (scalar u K).op := by
  ext x
  rw [scalar_in]
  change (∃ f ∈ K, op (u f) = x) ↔ x.unop ∈ scalar u K
  rw [scalar_in]
  exact exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun e => congrArg unop e,fun e => unop_injective e⟩

theorem scalar.inverse {a} (ha : a ∈ scalar u K) (ne : a ≠ 0) :
    ∃ b ∈ scalar u K, a*b = 1 := by
  obtain ⟨f,hf,rfl⟩ := scalar_in.mp ha
  have nf : f ≠ 0 := fun e => ne (by rw [e,map_zero])
  exact ⟨u f⁻¹,scalar.mk (K.inv_mem hf),by rw [← map_mul,mul_inv_cancel₀ nf,map_one]⟩

theorem scalar.rat [CharZero F] (u : F →+* A) (K) : Rational (scalar u K) := by
  intro n hn
  have h : (n : F) ∈ K := by simp
  exact ⟨_,scalar.mk (K.inv_mem h),by
    rw [← map_natCast u n,← map_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn),map_one]⟩

theorem scalar.clean (u : F →+* A) (K) : Clean (scalar u K) := by
  intro a ha b hb he
  by_cases h : b = 0
  · exact Or.inr h
  obtain ⟨c,_,ec⟩ := scalar.inverse hb h
  exact Or.inl (by simpa [mul_assoc,ec] using congrArg (· * c) he)

theorem scalar.reg (u : F →+* A) (K) : Regular (scalar u K) := by
  apply regular_of_cyclic
  intro p hp nz
  obtain ⟨c,hc,ec⟩ := scalar.inverse hp nz
  have top : (scalar u K).toAddSubgroup ≤ principal p (scalar u K) := by
    intro a ha
    exact in_principal.mpr ⟨c*a,(scalar u K).mul_mem hc ha,by rw [← mul_assoc,ec,one_mul]⟩
  exact fun _ mf w => ⟨0,fun n hn => le_antisymm (mf hn)
    ((w n).2.1.trans (top.trans (w 0).1))⟩

theorem scalar.rev (u : F →+* A) (K) : Regular (scalar u K).op := by
  rw [← scalar.opp_eq]
  exact scalar.reg _ _

theorem Frame.simple {B E : Subring A} (h : Frame E (scalar u K) B) : Simple B := by
  intro U cu lu z hz zb ne
  obtain ⟨a,ha,au,na⟩ := h.reduce
    (fun t ht y hy => U.sub_mem (cu hy (h.kb ht)) (lu t (h.kb ht) y hy)) zb hz ne
  obtain ⟨b,hb,he⟩ := scalar.inverse ha na
  rw [← he]
  exact cu au (h.kb hb)

end RingResearch.Infinite
