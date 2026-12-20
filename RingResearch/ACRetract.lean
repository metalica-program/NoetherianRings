module

public import RingResearch.ACIdeal
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section


/-!
# A test for nonprimitivity using ring endomorphisms

A sequence of unital endomorphisms eventually fixes each element.
In a left Noetherian ring every simple left module is then killed by
the kernel of one endomorphism. The test applies equally on the right.
-/

noncomputable section
namespace RingResearch.Infinite
open MulOpposite

variable {R : Type} [Ring R] {A : Type} [Ring A]

def Pointwise (π : ℕ → R →+* R) : Prop :=
  ∀ x : R, ∃ n, ∀ i : ℕ, n ≤ i → π i x = x

namespace Pointwise
variable {π : ℕ → R →+* R} (p : Pointwise π)
include p

theorem rev : Pointwise (fun n => RingHom.op (π n)) := by
  intro x
  obtain ⟨n,hn⟩ := p x.unop
  exact ⟨n,fun i hi => congrArg op (hn i hi)⟩

theorem stable [IsNoetherianRing R] (J : Ideal R) :
    ∃ i, J ≤ Ideal.comap (π i) J := by
  obtain ⟨S,fs,sp⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian J)
  choose f hf using p
  obtain ⟨i,hi⟩ := (fs.image f).bddAbove
  refine ⟨i,?_⟩
  rw [← sp]
  apply Submodule.span_le.mpr
  intro x hx
  change π i x ∈ Submodule.span R S
  rw [hf x i (hi (Set.mem_image_of_mem _ hx))]
  exact Submodule.subset_span hx

theorem maximal [IsNoetherianRing R] (J : Ideal R) (hJ : J.IsMaximal) :
    ∃ i, RingHom.ker (π i) ≤ J := by
  obtain ⟨i,hi⟩ := p.stable J
  have hc := Ideal.isMaximal_def.mp hJ
  rcases hi.eq_or_lt with e|h
  · refine ⟨i,?_⟩
    intro x hx
    rw [e,Ideal.mem_comap,RingHom.mem_ker.mp hx]
    exact J.zero_mem
  · have eq := hc.2 _ h
    have one := (Ideal.eq_top_iff_one _).mp eq
    rw [Ideal.mem_comap,map_one] at one
    exact (hc.1 ((J.eq_top_iff_one).mpr one)).elim

theorem simple [IsNoetherianRing R] (M : Type*) [AddCommGroup M] [Module R M]
    [IsSimpleModule R M] : ∃ i, RingHom.ker (π i) ≤ Module.annihilator R M := by
  have := IsSimpleModule.nontrivial R M
  obtain ⟨m,hm⟩ := exists_ne (0 : M)
  obtain ⟨i,hi⟩ := p.maximal _ (IsSimpleModule.ker_toSpanSingleton_isMaximal R hm)
  refine ⟨i,fun x hx => Module.mem_annihilator.mpr ?_⟩
  intro y
  obtain ⟨r,hr⟩ := IsSimpleModule.toSpanSingleton_surjective R hm y
  change r • m = y at hr
  rw [← hr,← mul_smul]
  exact hi ((RingHom.ker (π i)).mul_mem_right r hx)

theorem unfaithful [IsNoetherianRing R] (nonzero : ∀ i, RingHom.ker (π i) ≠ ⊥)
    (M : Type*) [AddCommGroup M] [Module R M] [IsSimpleModule R M] :
    ¬ FaithfulSMul R M := by
  obtain ⟨i,hi⟩ := p.simple M
  exact fun h => nonzero i (bot_unique (hi.trans (Module.annihilator_eq_bot.mpr h).le))

end Pointwise

namespace Tower
variable (r : Tower A)

theorem value (i) (x : r.S 0) : r.projection i x ∈ r.S 0 := by
  obtain ⟨d,hd,t,ht,e⟩ := r.decomposition i x.property
  obtain ⟨y,hy,he⟩ := r.last ht
  have val : r.projection i x = d := r.at_eq i hd hy (by rwa [← he])
  rw [val]
  have mem := (r.S 0).sub_mem x.property (r.pref_tail ht)
  rwa [← e,add_sub_cancel_right] at mem

def retract (i : ℕ) : r.S 0 →+* r.S 0 :=
  (r.projection i).codRestrict (r.S 0) (r.value i)

theorem ret_pointwise : Pointwise r.retract := by
  intro x
  obtain ⟨n,hn⟩ := x.property
  exact ⟨0+n,fun i hi => Subtype.ext (r.at_fixed _ (r.inc hi (r.bounded hn)))⟩

theorem ret_ker (i) : RingHom.ker (r.retract i) = r.prime i := by
  ext x
  rw [RingHom.mem_ker,r.mem_prime]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem ret_ne (i) : RingHom.ker (r.retract i) ≠ ⊥ := by
  rw [r.ret_ker]; exact r.nonzero _

theorem ret_op_ne (i) : RingHom.ker (RingHom.op (r.retract i)) ≠ ⊥ := by
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (r.ret_ne i)
  intro h
  have hy : op x ∈ RingHom.ker (RingHom.op (r.retract i)) :=
    RingHom.mem_ker.mpr (congrArg op (show r.retract i x = 0 from hx))
  rw [h] at hy
  exact nx (op_injective hy)

end Tower
end RingResearch.Infinite
