module

public import RingResearch.ADDescent
public import RingResearch.ACApply

@[expose] public section


/-!
# Upper bounds for the regular modules on both sides
-/

namespace RingResearch.Infinite
open MulOpposite Set

variable {A F : Type} [Ring A] [Field F]

theorem upper_anti {T : Subring A}
    (h : ∀ p ∈ T, p ≠ 0 → SmallC T p)
    {R : Type} [Ring R] (e : R →+ A) (einj : Function.Injective e)
    (em : ∀ x y, e (x*y) = e y * e x) (et : ∀ x, e x ∈ T)
    (onto : ∀ t ∈ T, ∃ x, e x = t) : Dev Ordinal.omega0 (Ideal R) := by
  apply dev_of_nz_intervals ⊥ (fun _ => bot_le)
  intro I J _ ni
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ni
  obtain ⟨n,hn⟩ := h (e x) (et x) (fun hz => nx (einj (hz.trans (map_zero e).symm)))
  let f (W : Icc I J) : Win T (principal (e x) T) T.toAddSubgroup := by
    refine ⟨W.val.toAddSubgroup.map e,?_,?_,?_⟩
    · intro y hy
      obtain ⟨t,ht,rfl⟩ := in_principal.mp hy
      obtain ⟨b,rfl⟩ := onto t ht
      exact AddSubgroup.mem_map.mpr ⟨b*x,W.val.mul_mem_left b (W.property.1 hx),em b x⟩
    · rintro _ ⟨y,_,rfl⟩
      exact et y
    · rintro _ ⟨y,hy,rfl⟩ t ht
      obtain ⟨b,rfl⟩ := onto t ht
      exact AddSubgroup.mem_map.mpr ⟨b*y,W.val.mul_mem_left b hy,em b y⟩
  refine .inr ⟨n,Ordinal.natCast_lt_omega0 _,Dev.pull hn (OrderEmbedding.ofMapLEIff f ?_)⟩
  intro U V
  constructor
  · intro le y hy
    have hv := le (show e y ∈ (f U).val from AddSubgroup.mem_map.mpr ⟨y,hy,rfl⟩)
    obtain ⟨z,hz,he⟩ := AddSubgroup.mem_map.mp hv
    exact einj he ▸ (show z ∈ V.val from hz)
  · exact fun le => AddSubgroup.map_mono (Submodule.toAddSubgroup_mono le)

theorem upper_right {T : Subring A} (h : ∀ p ∈ T, p ≠ 0 → SmallC T p) :
    Dev Ordinal.omega0 (Ideal Tᵐᵒᵖ) :=
  upper_anti h (T.subtype.toAddMonoidHom.comp (MulOpposite.opAddEquiv (α := T)).symm.toAddMonoidHom)
    (T.subtype_injective.comp unop_injective) (fun _ _ => rfl)
    (fun x => x.unop.property) (fun t ht => ⟨op ⟨t,ht⟩,rfl⟩)

theorem upper_left {T : Subring A} (h : ∀ p ∈ T.op, p ≠ 0 → SmallC T.op p) :
    Dev Ordinal.omega0 (Ideal T) :=
  upper_anti h ((MulOpposite.opAddEquiv (α := A)).toAddMonoidHom.comp T.subtype.toAddMonoidHom)
    (op_injective.comp T.subtype_injective) (fun _ _ => rfl)
    (fun x => x.property) (fun t ht => ⟨⟨t.unop,ht⟩,rfl⟩)

theorem Frame.small {B E : Subring A} {u : F →+* A} {K : Subfield F} [CharZero F]
    (h : Frame E (scalar u K) B) : Small B :=
  (h.dim (scalar.rat _ _) (scalar.reg _ _) (scalar.dim _ _)).2

theorem Frame.small_op {B E : Subring A} {u : F →+* A} {K : Subfield F} [CharZero F]
    (h : Frame E (scalar u K) B) : Small B.op := by
  have r := h.rev
  rw [← scalar.opp_eq] at r
  exact r.small

namespace Family
variable [Nontrivial A] [CharZero F] (p : Family A F)

theorem upperR : Dev Ordinal.omega0 (Ideal (p.tower.S 0)ᵐᵒᵖ) := by
  have h := p.tower.local_of_check p.checked
  exact upper_right (p.tower.direct.small_ordinary h.direct
    (fun i => (p.chart i).frame.small) h.firstR (fun i _ hz => p.tower.tail i hz))

theorem upperL : Dev Ordinal.omega0 (Ideal (p.tower.S 0)) := by
  have h := p.tower.local_of_check p.checked
  have db (i) : Small (p.tower.conjugate i).op := by
    rw [p.conjugate]
    exact (p.shifted i).frame.small_op
  exact upper_left (p.tower.reverse.small_reversed h.reverse
    (fun i => (p.chart i).frame.small_op) (fun i => ⟨_,db i,h.firstL i,p.tower.partner i⟩))

end Family
end RingResearch.Infinite
