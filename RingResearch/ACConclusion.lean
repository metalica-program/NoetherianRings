module

public import RingResearch.ACPrime

@[expose] public section


/-!
# A sufficient condition for a negative answer to 4a and 4c

This section concerns all nonzero two-sided ideals. The primes in the
descending chain are completely prime.
-/

namespace RingResearch.Infinite
open MulOpposite Height

variable {A : Type} [Ring A]

theorem Regular.of_anti {T : Subring A} (h : Regular T)
    {R : Type} [Ring R] (e : R →+ A) (einj : Function.Injective e)
    (em : ∀ x y, e (x*y) = e y * e x) (et : ∀ x, e x ∈ T)
    (onto : ∀ t ∈ T, ∃ x, e x = t) : IsNoetherianRing R := by
  rw [isNoetherianRing_iff,isNoetherian_iff,wellFoundedGT_iff_monotone_chain_condition]
  intro I
  let f (n : ℕ) := (I n).toAddSubgroup.map e
  have mf : Monotone f := fun _ _ h' =>
    AddSubgroup.map_mono (Submodule.toAddSubgroup_mono (I.monotone h'))
  have wf (n) : InWindow T ⊥ T.toAddSubgroup (f n) := by
    refine ⟨bot_le,?_,?_⟩
    · rintro _ ⟨x,_,rfl⟩
      exact et x
    · rintro _ ⟨x,hx,rfl⟩ y hy
      obtain ⟨z,rfl⟩ := onto y hy
      exact AddSubgroup.mem_map.mpr ⟨z*x,(I n).smul_mem z hx,em z x⟩
  obtain ⟨d,hd⟩ := h f mf wf
  exact ⟨d,fun n hn => Submodule.toAddSubgroup_injective
    (AddSubgroup.map_injective einj (hd n hn))⟩

theorem rightRing {T : Subring A} (h : Regular T) : IsNoetherianRing Tᵐᵒᵖ :=
  h.of_anti (T.subtype.toAddMonoidHom.comp (MulOpposite.opAddEquiv (α := T)).symm.toAddMonoidHom)
    (T.subtype_injective.comp unop_injective) (fun _ _ => rfl)
    (fun x => x.unop.property) (fun t ht => ⟨op ⟨t,ht⟩,rfl⟩)

theorem leftRing {T : Subring A} (h : Regular T.op) : IsNoetherianRing T :=
  h.of_anti ((MulOpposite.opAddEquiv (α := A)).toAddMonoidHom.comp T.subtype.toAddMonoidHom)
    (op_injective.comp T.subtype_injective) (fun _ _ => rfl)
    (fun x => x.property) (fun t ht => ⟨⟨t.unop,ht⟩,rfl⟩)

theorem subgroup_ideal {T : Subring A} (J : Ideal T) [J.IsTwoSided] :
    ClosedR T (J.toAddSubgroup.map T.subtype.toAddMonoidHom) := by
  rintro _ ⟨x,hx,rfl⟩ t ht
  let z : T := ⟨t,ht⟩
  exact AddSubgroup.mem_map.mpr ⟨x*z,J.mul_mem_right z hx,rfl⟩

theorem subgroup_left {T : Subring A} (J : Ideal T) :
    ∀ x ∈ T, ∀ y ∈ J.toAddSubgroup.map T.subtype.toAddMonoidHom,
      x*y ∈ J.toAddSubgroup.map T.subtype.toAddMonoidHom := by
  rintro x hx _ ⟨y,hy,rfl⟩
  let a : T := ⟨x,hx⟩
  exact AddSubgroup.mem_map.mpr ⟨a*y,J.mul_mem_left a hy,rfl⟩

theorem Simple.sandwich {D T : Subring A} (s : Simple D) (dt : D ≤ T)
    {V : AddSubgroup A} {p r : A} (hr : r*p ∈ D) (nz : r*p ≠ 0)
    (v : ∀ a ∈ D, ∀ t ∈ T, p*a*r*(p*t) ∈ V) :
    principal p T ≤ V := by
  let W : AddSubgroup A := {
    carrier := {x | ∀ a ∈ D, ∀ t ∈ T, p*a*x*t ∈ V}
    zero_mem' := by intro a ha t ht; simp
    add_mem' := by
      intro x y hx hy a ha t ht
      rw [mul_add,add_mul]
      exact V.add_mem (hx a ha t ht) (hy a ha t ht)
    neg_mem' := by
      intro x hx a ha t ht
      rw [mul_neg,neg_mul]
      exact V.neg_mem (hx a ha t ht)
  }
  have cw : ClosedR D W := by
    intro x hx b hb a ha t ht
    rw [mul_assoc (p*a),mul_assoc x,← mul_assoc (p*a)]
    exact hx a ha (b*t) (T.mul_mem (dt hb) ht)
  have lw : ∀ x ∈ D, ∀ y ∈ W, x*y ∈ W := by
    intro x hx y hy a ha t ht
    rw [← mul_assoc (p*a),mul_assoc p a x]
    exact hy (a*x) (D.mul_mem ha hx) t ht
  have rp : r*p ∈ W := by
    intro a ha t ht
    simpa only [mul_assoc] using v a ha t ht
  have one := s W cw lw _ rp hr nz
  intro z hz
  obtain ⟨t,ht,rfl⟩ := in_principal.mp hz
  simpa using one 1 D.one_mem t ht

namespace Tower
variable (r : Tower A)

theorem domain : IsDomain (r.S 0) := by
  have : Nontrivial (r.S 0) := ⟨1,0,fun e => r.unital (congrArg Subtype.val e)⟩
  have : NoZeroDivisors (r.S 0) := by
    constructor
    intro a b h
    exact (r.cleanS _ a.property b.property (congrArg Subtype.val h)).imp
      (fun e => Subtype.ext e) (fun e => Subtype.ext e)
  exact NoZeroDivisors.to_isDomain _

theorem below (J : Ideal (r.S 0)) [J.IsTwoSided] (nj : J ≠ ⊥) :
    ∃ n, r.prime n ≤ J := by
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nj
  obtain ⟨n,hn⟩ := x.property
  have xd : x.val ∈ r.D (n+1) := r.inc (by omega : 0+n ≤ n+1) (r.bounded hn)
  have nz : x.val ≠ 0 := fun e => nx (Subtype.ext e)
  let V := J.toAddSubgroup.map (r.S 0).subtype.toAddMonoidHom
  have xv : x.val ∈ V := AddSubgroup.mem_map.mpr ⟨x,hx,rfl⟩
  have le : principal (r.pref (n+1)) (r.S (n+1)) ≤ V := by
    apply (r.simple _).sandwich (r.ds _) ((r.D _).mul_mem xd (r.pref_in _))
      ((r.clean _).prod xd (r.pref_in _) nz (r.pref_ne _))
    intro a ha t ht
    exact subgroup_ideal J (subgroup_left J _ (r.pref_tail (r.ds _ ha)) _ xv)
      (r.pref_tail ht)
  refine ⟨n,?_⟩
  intro z hz
  have zv : z.val ∈ V := le (in_principal.mpr ((r.factor_prime n z).mp hz))
  obtain ⟨b,hb,he⟩ := AddSubgroup.mem_map.mp zv
  have e : b = z := Subtype.ext he
  exact e ▸ (show b ∈ J from hb)

theorem no_smallest (J : Ideal (r.S 0)) [J.IsTwoSided] (nj : J ≠ ⊥) :
    ∃ Q : Ideal (r.S 0), Q.IsTwoSided ∧ Q.IsPrime ∧ ⊥ < Q ∧ Q < J := by
  obtain ⟨i,h⟩ := r.below J nj
  exact ⟨r.prime (i+1),r.two _,r.completely_prime _,bot_lt_iff_ne_bot.mpr (r.nonzero _),
    lt_of_lt_of_le (r.descending _) h⟩

end Tower
end RingResearch.Infinite
