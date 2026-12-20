module

public import RingResearch.NHTransfer

@[expose] public section


/-!
# The ring k+(X-1)T and the two Noetherian conditions
-/

namespace RingResearch.Height.Poly
open MulOpposite

variable {H T k : Type} [CommRing H] [Ring T] [Field k] [Algebra k H] {σ : RingAut H}
variable (E : Poly σ T) (S : Separates k σ)

theorem mul_formula (S : Separates k σ) (c d : k) (t u : T) :
    E.scalar k (c*d) + E.w * (E.scalar k c * u + t * (E.scalar k d + E.w * u)) =
      (E.scalar k c + E.w * t) * (E.scalar k d + E.w * u) := by
  rw [add_mul,mul_add (E.scalar k c),map_mul,mul_add E.w,← mul_assoc E.w (E.scalar k c),E.w_comm S,
    mul_assoc (E.scalar k c),← mul_assoc E.w t,add_assoc]

def small (S : Separates k σ) : Subring T where
  carrier := {x | ∃ (c : k) (t : T), E.scalar k c + E.w * t = x}
  one_mem' := ⟨1,0,by simp⟩
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨c,t,rfl⟩ ⟨d,u,rfl⟩
    exact ⟨c+d,t+u,by rw [map_add,mul_add,add_add_add_comm]⟩
  mul_mem' := by
    rintro _ _ ⟨c,t,rfl⟩ ⟨d,u,rfl⟩
    exact ⟨c*d,_,E.mul_formula S c d t u⟩
  neg_mem' := by
    rintro _ ⟨c,t,rfl⟩
    exact ⟨-c,-t,by rw [map_neg,mul_neg,neg_add]⟩

theorem scalar_mem (c : k) : E.scalar k c ∈ E.small S := ⟨c,0,by simp⟩

theorem wmul_mem (t : T) : E.w * t ∈ E.small S := ⟨0,t,by simp⟩

theorem left_noeth [IsNoetherianRing H] : IsNoetherianRing (E.small S) := by
  apply noeth_inside (E.small S).subtype (E.small S).subtype_injective
  intro f hf cf ef
  apply E.stop_left_form S hf
  · exact fun n c => cf n ⟨_,E.scalar_mem S c⟩
  · exact fun n t => cf n ⟨_,E.wmul_mem S t⟩
  · intro n x hx
    obtain ⟨r,rfl⟩ := ef n x hx
    exact r.property

theorem right_noeth [IsNoetherianRing H] (S' : Separates k σ⁻¹) :
    IsNoetherianRing (E.small S)ᵐᵒᵖ := by
  apply noeth_inside (RingHom.op (E.small S).subtype)
  · intro x y h
    exact unop_injective ((E.small S).subtype_injective (op_injective h))
  intro f hf cf _
  apply E.opposite.stop_right_form S' hf
  · intro n c
    change ∀ z ∈ f n, E.opposite.C (algebraMap k H c) * z ∈ f n
    rw [E.op_C]
    exact cf n (op ⟨_,E.scalar_mem S c⟩)
  · intro n t
    rw [E.op_w]
    exact cf n (op ⟨_,E.wmul_mem S t.unop⟩)

theorem w_constant (x : T) {a : H} (h : E.w * x = E.C a) : x = 0 := by
  obtain ⟨n,hn⟩ := E.finite x
  change E.Fits x n at hn
  have dec (m : ℕ) (hm : E.Fits x m) : E.coeff m x = 0 := by
    have hc := congrArg (E.coeff (m+1)) h
    change E.coeff (m+1) ((E.X - 1) * x) = E.coeff (m+1) (E.term 0 a) at hc
    rw [sub_mul,one_mul,map_sub,E.coeff_X,hm _ (Nat.lt_succ_self _),sub_zero,
      E.other (Nat.succ_ne_zero _)] at hc
    exact σ.injective (hc.trans (map_zero σ).symm)
  induction n with
  | zero =>
    apply E.ext
    rintro (_|i)
    · rw [dec 0 hn,map_zero]
    · rw [hn _ (Nat.succ_pos i),map_zero]
  | succ n ih =>
    apply ih
    intro i hi
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with he | hh
    · subst i; exact dec _ hn
    · exact hn _ hh

variable [Nontrivial H]

theorem scalar_unique {a b : k} {s t : T}
    (he : E.scalar k a + E.w * s = E.scalar k b + E.w * t) : a = b := by
  have hh : E.w * (t-s) = E.C (algebraMap k H (a-b)) := by
    rw [mul_sub,map_sub,map_sub]
    apply (sub_eq_sub_iff_add_eq_add).mpr
    change _ + E.scalar k b = E.scalar k a + _
    rw [add_comm,he]
  have hz := E.w_constant _ hh
  rw [hz,mul_zero,eq_comm] at hh
  have zh : algebraMap k H (a-b) = 0 := E.C_inj (hh.trans (map_zero _).symm)
  by_contra ne
  exact ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)).map (algebraMap k H)).ne_zero zh

noncomputable def aug : E.small S →+* k where
  toFun x := Classical.choose x.property
  map_zero' := E.scalar_unique ((Classical.choose_spec
    (0 : E.small S).property).choose_spec.trans
    (show ((0 : E.small S) : T) = E.scalar k 0 + E.w * 0 by simp))
  map_one' := E.scalar_unique ((Classical.choose_spec
    (1 : E.small S).property).choose_spec.trans
    (show ((1 : E.small S) : T) = E.scalar k 1 + E.w * 0 by simp))
  map_add' := by
    intro x y
    obtain ⟨s,hs⟩ := Classical.choose_spec x.property
    obtain ⟨t,ht⟩ := Classical.choose_spec y.property
    obtain ⟨v,hv⟩ := Classical.choose_spec (x+y).property
    apply E.scalar_unique (s := v) (t := s+t)
    rw [hv,map_add,mul_add,add_add_add_comm,hs,ht]
    rfl
  map_mul' := by
    intro x y
    obtain ⟨s,hs⟩ := Classical.choose_spec x.property
    obtain ⟨t,ht⟩ := Classical.choose_spec y.property
    obtain ⟨v,hv⟩ := Classical.choose_spec (x*y).property
    apply E.scalar_unique (s := v)
      (t := E.scalar k (Classical.choose x.property) * t + s *
        (E.scalar k (Classical.choose y.property) + E.w * t))
    rw [hv,E.mul_formula S,hs,ht]
    rfl

theorem rep (x : E.small S) : ∃ t, E.scalar k (E.aug S x) + E.w * t = x.val :=
  Classical.choose_spec x.property

end RingResearch.Height.Poly
