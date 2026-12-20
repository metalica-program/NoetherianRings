module

public import RingResearch.ACPartnerRing

@[expose] public section


/-!
# Assembling the operator tower and its two residue calculations
-/

noncomputable section
namespace RingResearch.Infinite.Family
open MulOpposite
variable {A F : Type} [Ring A] [Field F] [Nontrivial A] [CharZero F] (p : Family A F)

def tower : Tower A where
  D := p.D
  X := p.X
  inc := p.mono
  reg n := (p.good n).2.1
  rev n := (p.good n).2.2
  clean n := (p.good n).1
  simple := p.simple
  xin i := p.dx (Nat.lt_succ_self i)
  xne := p.xne
  normal i d hd := by
    obtain ⟨b,hb,e⟩ := (p.rail i).go d hd
    exact ⟨b,p.pe _ hb,e⟩
  apart i _ hx h := (p.chart i).apart (p.partner_norm i) (fun c hc => by
    obtain ⟨d,hd,e⟩ := (p.rail i).back c hc
    exact ⟨d,hd,e.symm⟩) hx h

theorem conjugate (i) : p.tower.conjugate i = p.partner i := by
  apply le_antisymm
  · intro b hb
    obtain ⟨d,hd,e⟩ := hb.2
    obtain ⟨c,hc,ec⟩ := (p.rail i).go d hd
    have eq : b = c := (p.good _).1.left_cancel hb.1 (p.pe _ hc)
      (p.chart i).vert (p.xne i) (e.symm.trans ec)
    rwa [eq]
  · intro b hb
    exact ⟨p.pe _ hb,(p.rail i).back b hb⟩

theorem bend_step {i n} (h : i < n) (w) (hw : w ∈ p.k n)
    (he : p.tower.bend i n = p.X i+w) :
    p.tower.bend i (n+1) = p.tower.bend i n - p.correction i n := by
  have db : p.tower.bend i n ∈ p.D n := p.tower.bend_in _ _ h
  apply (p.good _).1.left_cancel (p.tower.bend_in i (n+1) (by omega))
    ((p.D _).sub_mem (p.mono (Nat.le_succ _) db) (p.kd _ (p.cp h))) (p.chart n).vert (p.xne n)
  change p.tower.X n * p.tower.bend i (n+1) = _
  rw [← p.tower.bend_mul _ _ h]
  change p.tower.bend i n * p.X n = p.X n * (p.tower.bend i n - p.correction i n)
  rw [he,add_mul,p.across h,p.old le_rfl hw,← mul_add,Z,sub_add_eq_add_sub]

theorem bend_form {i n} (h : i < n) :
    ∃ w ∈ p.k n, p.tower.bend i n = p.X i+w := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i = n
    · subst n
      exact ⟨0,(p.k _).zero_mem,by rw [Tower.bend,ite_eq_left rfl,add_zero]; rfl⟩
    have h' : i < n := by omega
    obtain ⟨w,hw,eq⟩ := ih h'
    exact ⟨w-p.correction i n,(p.k _).sub_mem (p.ki (Nat.le_succ n) hw) (p.cp h'),
      by rw [p.bend_step h' w hw eq,eq,add_sub_assoc]⟩

theorem bend_next {i n} (h : i < n) :
    p.tower.bend i (n+1) = p.tower.bend i n - p.correction i n := by
  obtain ⟨w,hw,he⟩ := p.bend_form h
  exact p.bend_step h w hw he

theorem firstR (n) : p.tower.direct.FirstKernel n (p.tower.D n) := by
  refine (p.original_norm n).first (p.kd n) ?_ (p.Xd n) (fun f _ => p.on_field n f)
    (p.constants n)
  intro b hb
  obtain ⟨d,hd,he⟩ := (p.rail n).go b hb
  exact in_principal.mpr ⟨d,p.pe _ hd,he.symm⟩

theorem firstL (n) : p.tower.reverse.FirstKernel n (p.tower.conjugate n).op := by
  rw [p.conjugate]
  have h := (p.partner_fits n).reverse (p.pe n) (p.kd _) (p.chart n).vert (p.all_field _ _)
  have lt : scalar (opp p.u) (p.K n) ≤ (p.partner n).op := by
    rw [scalar.opp_eq]; exact Subring.op_le_op_iff.mpr (p.kp n)
  have k : Horizontal (p.partner n).op (p.D (n+1)).op (-op (p.X n)) := by
    refine h.first lt ?_ (p.Xd n) ?_ (p.constants n)
    · intro b hb
      obtain ⟨d,hd,he⟩ := (p.rail n).back b.unop hb
      refine in_principal.mpr ⟨op d,p.mono (Nat.le_succ n) hd,?_⟩
      rw [neg_mul,mul_neg,← op_mul,he,op_mul,op_unop]
    · intro f _
      rw [opp_apply,br_vert,p.on_field,opp_apply]
  have z := k.neg
  rw [neg_neg] at z
  exact z

end RingResearch.Infinite.Family
