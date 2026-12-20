module

public import RingResearch.NHEigen

@[expose] public section


/-!
# A cyclic layer for the kernel of X-1 on T/U
-/

namespace RingResearch.Height.Poly

variable {H T k : Type} [CommRing H] [Ring T] [Field k] [Algebra k H] {σ : RingAut H}
variable (E : Poly σ T)

def ann (U : Ideal T) (v : T) : Ideal H where
  carrier := {h | E.C h * v ∈ U}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change E.C (a + b) * v ∈ U
    rw [map_add,add_mul]
    exact U.add_mem ha hb
  smul_mem' := by
    intro a b hb
    change E.C (a * b) * v ∈ U
    rw [map_mul,mul_assoc]
    exact U.mul_mem_left _ hb

theorem shift_diff (U : Ideal T) {v : T} (hv : E.w * v ∈ U) (a : H) :
    E.w * (E.C a * v) - E.C (σ a - a) * v ∈ U := by
  have eqn : E.w * (E.C a * v) - E.C (σ a - a) * v = E.C (σ a) * (E.w * v) := by
    rw [map_sub,w,sub_mul,one_mul,sub_mul,← mul_assoc E.X,E.XC,mul_assoc,
      sub_mul,one_mul,mul_sub,sub_sub_sub_cancel_right]
  rw [eqn]
  exact U.mul_mem_left _ hv

def scalar (k : Type) [Field k] [Algebra k H] : k →+* T :=
  E.C.comp (algebraMap k H)

theorem w_comm (S : Separates k σ) (c : k) :
    E.w * E.scalar k c = E.scalar k c * E.w := by
  change (E.X - 1) * E.C _ = E.C _ * (E.X - 1)
  rw [sub_mul,mul_sub,one_mul,mul_one,E.XC,S.fixed]

theorem cyclic (U : Ideal T) {v : T} (hv : E.w * v ∈ U) (t : T) :
    ∃ a, t * v - E.C a * v ∈ U := by
  induction t using E.induction with
  | hz => exact ⟨0,by simp⟩
  | ha u t hu ht =>
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := ht
    refine ⟨a+b,?_⟩
    rw [add_mul,map_add,add_mul,add_sub_add_comm]
    exact U.add_mem ha hb
  | ht i a =>
    have hi : E.X^i * v - v ∈ U := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ,mul_assoc]
        have h := U.mul_mem_left (E.X ^ i) hv
        rw [w,sub_mul,one_mul,mul_sub] at h
        simpa only [sub_add_sub_cancel] using U.add_mem h ih
    refine ⟨a,?_⟩
    rw [E.term_eq,mul_assoc,← mul_sub]
    exact U.mul_mem_left _ hi

theorem layer [IsNoetherianRing H] (S : Separates k σ) (U : Ideal T)
    (ex : ∃ v, E.w * v ∈ U ∧ v ∉ U) :
    ∃ (L : Ideal T) (v : T), U < L ∧ v ∈ L ∧
      ∀ z ∈ L, E.w * z ∈ U → ∃ c, z - E.scalar k c * v ∈ U := by
  let A := {J : Ideal H | ∃ v, E.w * v ∈ U ∧ v ∉ U ∧ E.ann U v = J}
  have hA : A.Nonempty := by
    obtain ⟨v,hv,nv⟩ := ex
    exact ⟨_,v,hv,nv,rfl⟩
  obtain ⟨J,⟨v,hv,nv,rfl⟩,hmax⟩ := wellFounded_gt.has_min A hA
  have na : E.ann U v ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one]
    change E.C 1 * v ∉ U
    rwa [map_one,one_mul]
  have sa (h) (hh : h ∈ E.ann U v) : σ h ∈ E.ann U v := by
    have h₁ : E.C (σ h - h) * v ∈ U :=
      (U.sub_mem_iff_right (U.mul_mem_left E.w hh)).mp (E.shift_diff U hv h)
    rw [map_sub,sub_mul] at h₁
    exact (U.sub_mem_iff_left hh).mp h₁
  let L := U ⊔ Ideal.span {v}
  have vl : v ∈ L := (le_sup_right : Ideal.span {v} ≤ L) (Ideal.subset_span rfl)
  refine ⟨L,v,lt_of_le_not_ge le_sup_left (fun h => nv (h vl)),vl,?_⟩
  intro z hz wz
  obtain ⟨y,hy,u,hu,hyu⟩ := Submodule.mem_sup.mp hz
  obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton'.mp hu
  obtain ⟨a,ha⟩ := E.cyclic U hv t
  have hza : z - E.C a * v ∈ U := by
    rw [← hyu,add_sub_assoc]
    exact U.add_mem hy ha
  have wa := U.mul_mem_left E.w hza
  rw [mul_sub] at wa
  have fa : σ a - a ∈ E.ann U v :=
    (U.sub_mem_iff_right ((U.sub_mem_iff_right wz).mp wa)).mp (E.shift_diff U hv a)
  obtain ⟨b,hb,c,hc⟩ := S.split _ na sa _ fa
  refine ⟨c,?_⟩
  let d := z - E.scalar k c * v
  have wd : E.w * d ∈ U := by
    unfold d
    rw [mul_sub,← mul_assoc E.w,E.w_comm S,mul_assoc]
    exact U.sub_mem wz (U.mul_mem_left _ hv)
  have hd : d - E.C (a - algebraMap k H c) * v ∈ U := by
    unfold d scalar
    rw [RingHom.comp_apply,map_sub,sub_mul,sub_sub_sub_cancel_right]
    exact hza
  have act (r) (hr : r * (a - algebraMap k H c) ∈ E.ann U v) :
      r ∈ E.ann U d := by
    have hh := U.mul_mem_left (E.C r) hd
    rw [mul_sub,← mul_assoc,← map_mul] at hh
    exact (U.sub_mem_iff_left hr).mp hh
  by_contra nd
  apply hmax _ ⟨d,wd,nd,rfl⟩
  exact lt_of_le_not_ge (fun r hr => act r ((E.ann U v).mul_mem_right _ hr))
    (fun h => hb (h (act b hc)))

end RingResearch.Height.Poly
