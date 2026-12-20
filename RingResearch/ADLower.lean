module

public import RingResearch.Cyclic
public import RingResearch.ACAdjacent

@[expose] public section


/-!
# Lower bounds from chains of completely prime two-sided ideals

The proof works in a possibly noncommutative ring without forming
quotients: modulo J, right multiplication by c^n remains cancellable.
-/

namespace RingResearch.Infinite
open MulOpposite Set Filter Order

variable {R : Type} [Ring R]

abbrev Over (J : Ideal R) := {I : Ideal R // J ≤ I}

namespace Over
variable {I J : Ideal R}

def steps (J : Ideal R) (c : R) (n : ℕ) : Over J :=
  ⟨J ⊔ Above.powers c n,le_sup_left⟩

theorem anti (J : Ideal R) (c : R) : Antitone (steps J c) :=
  fun _ _ le => sup_le_sup le_rfl (Above.powers_anti c le)

theorem cancel (hj : J.IsPrime) {c : R} (hc : c ∉ J) {a : R} (n : ℕ) (h : a*c^n ∈ J) :
    a ∈ J := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ,← mul_assoc] at h
    exact ih ((hj.mem_or_mem h).resolve_right hc)

def layer (le : J ≤ I) (hj : J.IsPrime) {c} (hc : c ∈ I) (nc : c ∉ J) (n : ℕ) :
    Over I ↪o Icc (steps J c (n+1)) (steps J c n) := by
  let f := LinearMap.mulRight R (c^n)
  let g (U : Over I) : Over J := ⟨J ⊔ Submodule.map f U.val,le_sup_left⟩
  have mem (U : Over I) : g U ∈ Icc (steps J c (n+1)) (steps J c n) := by
    constructor
    · change J ⊔ Above.powers c (n+1) ≤ J ⊔ Submodule.map f U.val
      apply sup_le_sup le_rfl
      rw [Above.powers,Ideal.span_singleton_le_iff_mem]
      exact Submodule.mem_map.mpr ⟨c,U.property hc,(pow_succ' c n).symm⟩
    · change J ⊔ Submodule.map f U.val ≤ J ⊔ Above.powers c n
      apply sup_le_sup le_rfl
      intro x hx
      obtain ⟨w,_,rfl⟩ := Submodule.mem_map.mp hx
      exact Ideal.mem_span_singleton'.mpr ⟨w,rfl⟩
  refine OrderEmbedding.ofMapLEIff (fun U => ⟨g U,mem U⟩) ?_
  intro U V
  constructor
  · intro h x hx
    have e : f x ∈ (g V).val := h (show f x ∈ (g U).val from
      Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨x,hx,rfl⟩))
    obtain ⟨j,hj',y,hy,eq⟩ := Submodule.mem_sup.mp e
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hy
    have diff : (x-z)*c^n ∈ J := by
      change f (x-z) ∈ J
      rwa [map_sub,← eq,add_sub_cancel_right]
    simpa using V.val.add_mem (V.property (le (cancel hj nc _ diff))) hz
  · intro h
    change J ⊔ Submodule.map f U.val ≤ J ⊔ Submodule.map f V.val
    exact sup_le_sup le_rfl (Submodule.map_mono (show U.val ≤ V.val from h))

theorem drop {a : Ord} (lt : J < I) (hj : J.IsPrime) (d : Dev a (Over J)) :
    Below a (Over I) := by
  obtain ⟨c,hc,nc⟩ := Set.exists_of_ssubset (show (J : Set R) ⊂ I from lt)
  obtain ⟨n,hn⟩ := (dev_iff.mp d _ (anti J c)).exists
  exact hn.pull (layer lt.le hj hc nc n)

theorem lower {P : ℕ → Ideal R} (h : StrictAnti P) (q : ∀ i, (P i).IsPrime)
    (n : ℕ) : ¬ Below n (Over (P n)) := by
  induction n with
  | zero =>
    rintro (hs|⟨a,ha,_⟩)
    · exact (q 0).1 (congrArg Subtype.val
        (hs.elim ⟨P 0,le_rfl⟩ ⟨⊤,le_top⟩))
    · rw [Nat.cast_zero] at ha
      exact not_lt_zero ha
  | succ n ih =>
    rw [Nat.cast_succ,← succ_eq_add_one,below_succ_iff]
    exact fun hd => ih (drop (h n.lt_succ_self) (q _) hd)

theorem omega {P : ℕ → Ideal R} (h : StrictAnti P) (q : ∀ i, (P i).IsPrime) :
    ¬ Below Ordinal.omega0 (Ideal R) := by
  rintro (hs|⟨a,ha,hd⟩)
  · exact (q 0).1 (hs.elim _ _)
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp ha
  exact lower h q (n+1) (.inr ⟨n,Nat.cast_lt.mpr n.lt_succ_self,
    hd.pull (OrderEmbedding.subtype _)⟩)

end Over

theorem prime_op (J : Ideal R) [J.IsTwoSided] (h : J.IsPrime) : (fromLeft J).IsPrime := by
  constructor
  · rw [Ideal.ne_top_iff_one]
    exact ((Ideal.ne_top_iff_one J).mp h.1 : (1:R) ∉ J)
  · intro x y hx
    exact (h.mem_or_mem (show y.unop*x.unop ∈ J from hx)).symm

theorem lower_op {P : ℕ → Ideal R} (two : ∀ i, (P i).IsTwoSided)
    (h : StrictAnti P) (q : ∀ i, (P i).IsPrime) :
    ¬ Below Ordinal.omega0 (Ideal Rᵐᵒᵖ) := by
  let F (n : ℕ) := @fromLeft R _ (P n) (two n)
  refine Over.omega (P := F) ?_ (fun i => @prime_op R _ _ (two i) (q i))
  intro i j lt
  exact lt_of_le_not_ge (fun _ hx => (h lt).le hx)
    (fun e => (h lt).not_ge (fun x hx => e (show op x ∈ F i from hx)))

end RingResearch.Infinite
