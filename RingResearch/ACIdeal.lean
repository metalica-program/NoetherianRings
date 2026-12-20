module

public import RingResearch.ACConclusion

@[expose] public section


/-!
# The entire lattice of two-sided ideals

The simplicity hypothesis forces a jump by one step whenever a
two-sided ideal strictly contains one of the prescribed kernels.
-/

namespace RingResearch.Infinite.Tower

variable {A : Type} [Ring A] (r : Tower A)

theorem covers_prefix (i : ℕ) {J : Ideal (r.S 0)} [J.IsTwoSided]
    (h : r.prime i < J) {z : r.S 0}
    (hz : ∃ t ∈ r.S i, r.pref i * t = z.val) : z ∈ J := by
  obtain ⟨y,hy,ny⟩ := Set.exists_of_ssubset (show (r.prime i : Set (r.S 0)) ⊂ J from h)
  obtain ⟨a,ha,t,ht,e⟩ := r.decomposition i y.property
  let w : r.S 0 := ⟨_,r.pref_tail ht⟩
  have hw : w ∈ r.prime i := (r.factor_prime i w).mpr ⟨t,ht,rfl⟩
  let x := y - w
  have hx : x ∈ J := J.sub_mem hy (h.le hw)
  have xd : x.val ∈ r.D i := by
    change y.val - r.pref (i+1) * t ∈ r.D i
    rwa [← e,add_sub_cancel_right]
  have nz : x.val ≠ 0 := by
    intro he
    have eq : y = w := sub_eq_zero.mp (Subtype.ext he)
    exact ny (eq.symm ▸ hw)
  let V := J.toAddSubgroup.map (r.S 0).subtype.toAddMonoidHom
  have xv : x.val ∈ V := AddSubgroup.mem_map.mpr ⟨x,hx,rfl⟩
  have le : principal (r.pref i) (r.S i) ≤ V := by
    apply (r.simple _).sandwich (r.ds _) ((r.D _).mul_mem xd (r.pref_in _))
      ((r.clean _).prod xd (r.pref_in _) nz (r.pref_ne _))
    intro b hb u hu
    exact subgroup_ideal J (subgroup_left J _ (r.pref_tail (r.ds _ hb)) _ xv)
      (r.pref_tail hu)
  obtain ⟨b,hb,he⟩ := AddSubgroup.mem_map.mp (le (in_principal.mpr hz))
  exact (show b = z from Subtype.ext he) ▸ (show b ∈ J from hb)

theorem classify (J : Ideal (r.S 0)) [J.IsTwoSided] (nj : J ≠ ⊥) (pj : J ≠ ⊤) :
    ∃! n, J = r.prime n := by
  have st : StrictAnti r.prime := strictAnti_nat_of_succ_lt r.descending
  suffices ∃ n, J = r.prime n by
    obtain ⟨n,hn⟩ := this
    exact ⟨n,hn,fun i hi => st.injective (hi.symm.trans hn)⟩
  obtain ⟨n,hn⟩ := r.below J nj
  induction n with
  | zero =>
    rcases hn.eq_or_lt with h | h
    · exact ⟨0,h.symm⟩
    · exact (pj ((J.eq_top_iff_one).mpr
        (r.covers_prefix 0 h ⟨1,(r.S _).one_mem,mul_one _⟩))).elim
  | succ i ih =>
    rcases hn.eq_or_lt with h | h
    · exact ⟨_,h.symm⟩
    · exact ih (fun z hz => r.covers_prefix (i+1) h ((r.factor_prime i z).mp hz))

theorem all_prime (J : Ideal (r.S 0)) [J.IsTwoSided] (pj : J ≠ ⊤) : J.IsPrime := by
  by_cases h : J = ⊥
  · subst J
    let := r.domain
    exact Ideal.isPrime_bot
  obtain ⟨i,e,_⟩ := r.classify J h pj
  rw [e]
  exact r.completely_prime i

theorem product (I J : Ideal (r.S 0)) [I.IsTwoSided] [J.IsTwoSided] :
    I * J = I ⊓ J := by
  refine le_antisymm (le_inf Ideal.mul_le_left Ideal.mul_le_right) ?_
  by_cases h : I * J = ⊤
  · rw [h]; exact le_top
  intro x hx
  exact ((r.all_prime _ h).mem_or_mem (Ideal.mul_mem_mul hx.1 hx.2)).elim id id

end RingResearch.Infinite.Tower
