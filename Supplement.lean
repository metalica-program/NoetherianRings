module

public import RingResearch.ModulePairs
public import RingResearch.NHFinal
public import RingResearch.ACUnified

@[expose] public section

/-! Additional proofs for the three papers. Only the original library and Mathlib are imported. -/

/- GridAll -/
section
namespace RingResearch
theorem grid_pos (n : ℕ) (hn : 0 < n) : Nonempty (Listing (Grid n)) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Listing.exists_listing Grid.weight Grid.weight_strict (Grid.weight_finite n)

theorem finite_pairs (n : ℕ) (hn : 0 < n) : ModulePair 2 ((n : Ord)+1) := by
  obtain ⟨p⟩ := grid_pos n hn
  exact (realizes_of_listing p (Grid.acc n) (Grid.dimension n)).modulePair

theorem all_pairs (δ : Ord) (h : (∃ n : ℕ, 0 < n ∧ δ = n) ∨ δ = Ordinal.omega0) :
    ModulePair 2 (δ+1) := by
  rcases h with ⟨n,hn,rfl⟩ | rfl
  · exact finite_pairs n hn
  · exact two_omega_succ.modulePair

end RingResearch
end

/- Maximal -/
section
namespace RingResearch
open Height
variable {G H A : Type} [AddCommGroup G] [CommRing H] [Ring A] {α : Action G H}

/-- In a prime left Artinian factor any strictly larger two-sided ideal is improper. -/
theorem maxOfDcc (J : Ideal A) (hj : Ordinary J)
    (dcc : ∀ f : ℕ → Ideal A, StrictAnti f → (∀ i, J ≤ f i) → False)
    (I : Ideal A) [I.IsTwoSided] (lt : J < I) : I = ⊤ := by
  classical
  have := hj.1
  obtain ⟨L,_,hL,minL⟩ := minimal_of_dcc (fun L => J < L)
    (fun f hf h => dcc f hf (fun i => (h i).le)) (lt_top_iff_ne_top.mpr hj.2.1)
  obtain ⟨l,hl,nl⟩ := Set.not_subset.mp hL.not_ge
  let Good (K : Ideal A) := J ≤ K ∧ ∃ k ∈ K, 1-k ∈ I
  have ht : Good ⊤ := ⟨le_top,1,Submodule.mem_top,by simp⟩
  obtain ⟨K,_,⟨hk,k,kk,ki⟩,minK⟩ := minimal_of_dcc Good
    (fun f hf h => dcc f hf (fun i => (h i).1)) ht
  by_contra hn
  have nk : k ∉ J := fun h => hn (I.eq_top_of_isUnit_mem
    (show (1:A) ∈ I by simpa using I.add_mem ki (lt.le h)) isUnit_one)
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp lt.not_ge
  have sep {a b : A} (ha : a ∉ J) (hb : b ∉ J) : ∃ t, a*t*b ∉ J := by
    by_contra! h
    exact hb ((hj.2.2 a b h).resolve_left ha)
  obtain ⟨s,hs⟩ := sep nx nk
  obtain ⟨t,ht'⟩ := sep hs nl
  let a := t*l
  let y := x*s*k
  have ya : y*a ∉ J := by unfold a y; rwa [← mul_assoc]
  have yk : y ∈ K := K.mul_mem_left _ kk
  have yi : y ∈ I := I.mul_mem_right _ (I.mul_mem_right _ hx)
  have la : a ∈ L := L.mul_mem_left _ hl
  have eq : J ⊔ Ideal.span {y*a} = L := by
    have le : J ⊔ Ideal.span {y*a} ≤ L :=
      sup_le hL.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (L.mul_mem_left _ la)))
    exact le.eq_or_lt.resolve_right fun h => minL _ h
      (lt_of_le_not_ge le_sup_left (fun e => ya (e ((show Ideal.span {y*a} ≤ J ⊔ _ from le_sup_right)
        (Ideal.mem_span_singleton_self _)))))
  have ka : k*a ∈ J ⊔ Ideal.span {y*a} := eq.symm ▸ L.mul_mem_left _ la
  obtain ⟨j,hj',b,hb,he⟩ := Submodule.mem_sup.mp ka
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton'.mp hb
  let U := K ⊓ Submodule.comap (LinearMap.mulRight A a) J
  have uk : U < K := lt_of_le_not_ge inf_le_left (fun h => ya (h yk).2)
  apply minK U uk
  refine ⟨le_inf hk (fun z hz => J.mul_mem_right a hz),k-c*y,⟨K.sub_mem kk (K.mul_mem_left _ yk),?_⟩,?_⟩
  · change (k-c*y)*a ∈ J
    rw [sub_mul,mul_assoc,← he,add_sub_cancel_right]
    exact hj'
  · rw [sub_sub_eq_add_sub,add_sub_right_comm]
    exact I.add_mem ki (I.mul_mem_left _ yi)

end RingResearch
end

/- Slice -/
section
namespace RingResearch
open Height
variable {G H A : Type} [AddCommGroup G] [CommRing H] [Ring A] {α : Action G H}

abbrev Slice (J : Ideal A) (x : A) := {I : Ideal A // J ≤ I ∧ x ∈ I}
theorem splitSlice (J : Ideal A) [J.IsTwoSided] (x y : A)
    (hx : WellFoundedLT (Slice J x)) (hy : WellFoundedLT (Slice J y)) :
    WellFoundedLT (Slice J (x*y)) := by
  let f (I : Slice J (x*y)) := Above.split x y ⟨I.val,I.property.2⟩
  let g (I : Slice J (x*y)) : Slice J x × Slice J y :=
    (⟨(f I).1.val,fun a ha => I.property.1 (J.mul_mem_right y ha),(f I).1.property⟩,
     ⟨(f I).2.val,I.property.1.trans le_sup_left,(f I).2.property⟩)
  have st : StrictMono g := by
    intro I L lt
    have h := Above.split_strict x y
      (show (⟨I.val,I.property.2⟩ : Above (x*y)) < ⟨L.val,L.property.2⟩ from lt)
    exact h
  exact st.wellFoundedLT

namespace Frame
variable (E : Frame α A) (D : Roots α) (J : Ideal A) [J.IsTwoSided]
theorem avoidList (b : G) (l : List G) (he : b ∉ l) : ¬ D.c b ∣ (l.map D.c).prod := by
  induction l with
  | nil => exact (D.prime _).not_dvd_one
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons,(D.prime _).dvd_mul]
    exact not_or.mpr ⟨D.distinct (fun eq => he (by rw [eq]; simp)),
      ih (fun h => he (List.mem_cons_of_mem _ h))⟩
theorem slicePrime (l : List G) (hm : E.scalar (l.map D.c).prod ∈ J) (b : G) :
    WellFoundedLT (Slice J (E.scalar (D.c b))) := by
  classical
  let f (I : Slice J (E.scalar (D.c b))) : Set {i // i ∈ l} :=
    {i | E.term (i.val-b) 1 ∈ I.val}
  have st : StrictMono f := by
    intro I L lt
    refine lt_of_le_not_ge (fun i hi => lt.le hi) ?_
    intro le
    apply lt.not_ge
    intro x hx
    apply (E.mem_iff D b ⟨I.val,I.property.2⟩ x).mpr
    intro g hg
    have h := (E.mem_iff D b ⟨L.val,L.property.2⟩ x).mp hx g hg
    by_cases he : g+b ∈ l
    · have hi : (⟨g+b,he⟩ : {i // i ∈ l}) ∈ f L := by
        change E.term (g+b-b) 1 ∈ L.val
        rwa [add_sub_cancel_right]
      have ha : E.term (g+b-b) 1 ∈ I.val := le hi
      rwa [add_sub_cancel_right] at ha
    · have nd : ¬ D.c (g+b) ∣ (l.map D.c).prod := by
        exact avoidList D _ l he
      have hq := I.property.1 (J.mul_mem_right (E.term g 1) hm)
      rw [E.scalar_term,mul_one] at hq
      exact E.recover D b ⟨I.val,I.property.2⟩ g _ hq nd
  exact st.wellFoundedLT

include E D in
theorem factorDCC [Binary G] [Nontrivial H] [IsDomain A] (hj : J ≠ ⊥) :
    ∀ f : ℕ → Ideal A, StrictAnti f → (∀ i, J ≤ f i) → False := by
  obtain ⟨x,hx,hm⟩ := E.crossing J hj
  obtain ⟨u,hu,l,eq⟩ := D.factor x hx
  rw [eq,map_mul] at hm
  obtain ⟨v,hv⟩ := (hu.map E.scalar).exists_left_inv
  have h := J.mul_mem_left v hm
  rw [← mul_assoc,hv,one_mul] at h
  have all (s : List G) : WellFoundedLT (Slice J (E.scalar (s.map D.c).prod)) := by
    induction s with
    | nil =>
      rw [List.map_nil,List.prod_nil,map_one]
      have : Subsingleton (Slice J 1) := by
        constructor
        intro I L
        exact Subtype.ext ((I.val.eq_top_of_isUnit_mem I.property.2 isUnit_one).trans
          (L.val.eq_top_of_isUnit_mem L.property.2 isUnit_one).symm)
      infer_instance
    | cons b s ih =>
      rw [List.map_cons,List.prod_cons,map_mul]
      exact splitSlice J _ _ (E.slicePrime D J l h b) ih
  have := all l
  intro f hf le
  exact not_strictAnti_of_wellFoundedLT
    (fun n => (⟨f n,le n,le n h⟩ : Slice J (E.scalar (l.map D.c).prod))) (fun _ _ lt => hf lt)

end Frame
end RingResearch

namespace RingResearch
open Height
variable {G H A : Type} [AddCommGroup G] [CommRing H] [Ring A] {α : Action G H}

/-- The ordinary prime spectrum has a strict pair and no strict triple. -/
def ClassicalOne (A : Type) [Ring A] : Prop :=
  Ordinary (⊥ : Ideal A) ∧ (∃ J : Ideal A, Ordinary J ∧ ⊥ < J) ∧
    ∀ I J : Ideal A, Ordinary I → J.IsTwoSided → ⊥ < I → I < J → J = ⊤

namespace Frame
variable (E : Frame α A) (D : Roots α) [Binary G]
theorem residuePrime (h : ∀ g : G, g ≠ 0 → D.c 0 ∣ E.C g g) :
    ∃ J : Ideal A, Ordinary J ∧ ⊥ < J := by
  let c := D.c 0
  have eq (x y : A) : c ∣ E.coeff 0 (x*y) - E.coeff 0 x * E.coeff 0 y := by
    induction x using E.induction with
    | hzero => simp
    | hadd a b ha hb =>
      rw [add_mul,map_add,map_add,add_mul,add_sub_add_comm]
      exact dvd_add ha hb
    | hsingle g a =>
      have hm := E.coeff_mul_term g g a y
      rw [Binary.twice] at hm
      rw [hm]
      by_cases hg : g = 0
      · subst g
        rw [E.same,α.act_zero,E.C_zero,mul_one,sub_self]
        exact dvd_zero _
      rw [E.other (Ne.symm hg),zero_mul,sub_zero]
      exact dvd_mul_of_dvd_right (h g hg) _
  have mul (x y : A) : c ∣ E.coeff 0 (x*y) ↔ c ∣ E.coeff 0 x ∨ c ∣ E.coeff 0 y := by
    rw [← (D.prime 0).dvd_mul]
    exact ⟨fun z => by simpa using dvd_sub z (eq x y),
      fun z => by simpa using dvd_add (eq x y) z⟩
  let J : Ideal A :=
    { carrier := {x | c ∣ E.coeff 0 x}
      zero_mem' := by simp
      add_mem' := by intro a b ha hb; change c ∣ E.coeff 0 (a+b); rw [map_add]; exact dvd_add ha hb
      smul_mem' := fun a b hb => (mul a b).mpr (.inr hb) }
  have t : J.IsTwoSided := by
    constructor
    intros
    apply (mul _ _).mpr
    exact .inl (by assumption)
  have p : J.IsPrime := by
    constructor
    · intro he
      have hh : c ∣ E.coeff 0 (E.term 0 1) := show E.term 0 1 ∈ J by rw [he]; trivial
      rw [E.same] at hh
      exact (D.prime _).not_dvd_one hh
    · exact fun {x y} => (mul x y).mp
  refine ⟨J,ordinary_of_complete t p,lt_of_le_not_ge bot_le (fun le => ?_)⟩
  have z : E.term 0 c ∈ J := by change c ∣ E.coeff 0 (E.term 0 c); rw [E.same]
  exact (D.prime 0).ne_zero (E.scalar_inj ((Ideal.mem_bot.mp (le z)).trans (map_zero E.scalar).symm))
end Frame
open Model
theorem classicalOne {X : Type} [PartialOrder X] (p : Listing X) : ClassicalOne (RingOf p) := by
  let E := (twisted p).frame
  have h (g : Bits) (hg : g ≠ 0) : roots.c 0 ∣ E.C g g := by
    by_contra hn
    have he := (law p 0 g g).mp hn
    simp only [zero_add,Binary.twice,Bits.levels,Bits.base,p.d_from_zero,p.d_to_zero,add_zero] at he
    apply hg
    ext i
    by_contra hi
    have ini : i ∈ g.support := Finsupp.mem_support_iff.mpr hi
    have hh : i+1 ≤ Bits.level g := Finset.le_sup (f := Nat.succ) ini
    change Bits.level g = 0 at he
    omega
  refine ⟨ordinary_of_complete inferInstance (by infer_instance),E.residuePrime roots h,?_⟩
  intro I J hi hj lt hl
  have := hi.1
  exact maxOfDcc I hi (E.factorDCC roots I lt.ne') J hl
def FullPair (d : Ord) : Prop :=
  ∃ (A : Type) (_ : Ring A), IsDomain A ∧ IsNoetherianRing A ∧ IsNoetherianRing Aᵐᵒᵖ ∧
    KrullEq A 2 A ∧ KrullEq Aᵐᵒᵖ (d+1) Aᵐᵒᵖ ∧ ClassicalOne A
theorem fullListing {X : Type} [PartialOrder X] (p : Listing X) {d : Ord}
    (ha : WellFoundedGT (Ups X)) (hd : ExactDev d (Ups X)) : FullPair d := by
  obtain ⟨hl,hr,l,r⟩ := (twisted p).frame.formula roots Bits.levels p (law p) ha hd
  exact ⟨RingOf p,inferInstance,domain p,hl,hr,krullEq_iff.mpr l,krullEq_iff.mpr r,classicalOne p⟩
theorem paperOne (d : Ord) (h : (∃ n : ℕ, 0 < n ∧ d = n) ∨ d = Ordinal.omega0) : FullPair d := by
  rcases h with ⟨n,hn,rfl⟩ | rfl
  · exact fullListing (grid_pos n hn).some (Grid.acc n) (Grid.dimension n)
  · exact fullListing Listing.layers.some Layers.acc Layers.dimension

end RingResearch
end

/- Proper -/
section
namespace RingResearch.Infinite
def ProperFinite (R : Type) [Ring R] : Prop :=
  ∀ I : Ideal R, I ≠ ⊥ → ∃ n : ℕ, KrullLE R (n : Ord) (R ⧸ I)
open MulOpposite Set

variable {A F : Type} [Ring A] [Field F]

theorem proper_anti {T : Subring A}
    (h : ∀ p ∈ T, p ≠ 0 → SmallC T p)
    {R : Type} [Ring R] (e : R →+ A) (einj : Function.Injective e)
    (em : ∀ x y, e (x*y) = e y * e x) (et : ∀ x, e x ∈ T)
    (onto : ∀ t ∈ T, ∃ x, e x = t) : ProperFinite R := by
  intro I ni
  let J : Ideal R := ⊤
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
  have hd : Dev (n : Ord) (Icc I J) := by
    refine Dev.pull hn (OrderEmbedding.ofMapLEIff f ?_)
    intro U V
    constructor
    · intro le y hy
      have hv := le (show e y ∈ (f U).val from AddSubgroup.mem_map.mpr ⟨y,hy,rfl⟩)
      obtain ⟨z,hz,he⟩ := AddSubgroup.mem_map.mp hv
      exact einj he ▸ (show z ∈ V.val from hz)
    · exact fun le => AddSubgroup.map_mono (Submodule.toAddSubgroup_mono le)
  let g : Ici I ↪o Icc I J := OrderEmbedding.ofMapLEIff
    (fun W => ⟨W.val,W.property,le_top⟩) (fun _ _ => Iff.rfl)
  exact ⟨n,krullLE_iff.mpr ((hd.pull g).pull (Submodule.comapMkQRelIso I).toOrderEmbedding)⟩

theorem proper_right {T : Subring A} (h : ∀ p ∈ T, p ≠ 0 → SmallC T p) :
    ProperFinite Tᵐᵒᵖ :=
  proper_anti h (T.subtype.toAddMonoidHom.comp (MulOpposite.opAddEquiv (α := T)).symm.toAddMonoidHom)
    (T.subtype_injective.comp unop_injective) (fun _ _ => rfl)
    (fun x => x.unop.property) (fun t ht => ⟨op ⟨t,ht⟩,rfl⟩)

theorem proper_left {T : Subring A} (h : ∀ p ∈ T.op, p ≠ 0 → SmallC T.op p) :
    ProperFinite T :=
  proper_anti h ((MulOpposite.opAddEquiv (α := A)).toAddMonoidHom.comp T.subtype.toAddMonoidHom)
    (op_injective.comp T.subtype_injective) (fun _ _ => rfl)
    (fun x => x.property) (fun t ht => ⟨⟨t.unop,ht⟩,rfl⟩)

namespace Family
variable [Nontrivial A] [CharZero F] (p : Family A F)

theorem properR : ProperFinite (p.tower.S 0)ᵐᵒᵖ := by
  have h := p.tower.local_of_check p.checked
  exact proper_right (p.tower.direct.small_ordinary h.direct
    (fun i => (p.chart i).frame.small) h.firstR (fun i _ hz => p.tower.tail i hz))

theorem properL : ProperFinite (p.tower.S 0) := by
  have h := p.tower.local_of_check p.checked
  have db (i) : Small (p.tower.conjugate i).op := by
    rw [p.conjugate]
    exact (p.shifted i).frame.small_op
  exact proper_left (p.tower.reverse.small_reversed h.reverse
    (fun i => (p.chart i).frame.small_op) (fun i => ⟨_,db i,h.firstL i,p.tower.partner i⟩))

end Family
attribute [local instance] coeffZero opNontrivial
theorem properBoth : ProperFinite (exampleTower.S 0) ∧ ProperFinite (exampleTower.S 0)ᵐᵒᵖ :=
  ⟨system.family.properL,system.family.properR⟩


noncomputable section
local notation "R₀" => exampleTower.S 0
local notation "D₀" => exampleTower.D 0
def qmap : ℚ →+* Ambient := (Fields.coeff Coeff).comp (algebraMap ℚ Coeff)

theorem stageZero (a : Ambient) : a ∈ D₀ ↔ ∃ q : ℚ, qmap q = a := by
  change a ∈ system.family.seg 0 0 ↔ _
  rw [Family.seg_base]
  change a ∈ scalar (Fields.coeff Coeff) ((Space.standard Var).K 0) ↔ _
  rw [scalar_in]
  constructor
  · rintro ⟨f,hf,rfl⟩
    have le : (Space.standard Var).K 0 ≤ (algebraMap ℚ Coeff).fieldRange := by
      apply Subfield.closure_le.mpr
      rintro z ⟨i,hi,_⟩
      exact (Nat.not_lt_zero _ hi).elim
    obtain ⟨q,rfl⟩ := RingHom.mem_fieldRange.mp (le hf)
    exact ⟨q,rfl⟩
  · rintro ⟨q,rfl⟩
    exact ⟨q,SubfieldClass.ratCast_mem _ q,by simp [qmap]⟩

def rationalMap : ℚ →+* R₀ := qmap.codRestrict (exampleTower.S 0)
  (fun q => exampleTower.ds 0 ((stageZero _).mpr ⟨q,rfl⟩))

theorem centralRat {B : Type} [Ring B] (i : ℚ →+* B) (q : ℚ) (x : B) :
    i q * x = x * i q := by
  have u := (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero (R := ℚ) |>.mpr q.den_nz)).map i
  have h : i q * i q.den = (q.num : B) := by
    rw [← map_mul,← map_intCast i,show q * (q.den : ℚ) = q.num from
      (eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz)).mp (Rat.num_div_den q).symm]
  apply u.mul_left_inj.mp
  rw [mul_assoc,show x*i q.den = i q.den*x by rw [map_natCast]; exact (Nat.cast_commute _ x).eq.symm,
    ← mul_assoc,h,mul_assoc x,h]
  exact (Int.cast_commute _ x).eq

@[instance_reducible] def rationalAlgebra : Algebra ℚ (exampleTower.S 0) := rationalMap.toAlgebra' (centralRat _)

def stageEquiv : ℚ ≃+* D₀ := by
  let f := qmap.codRestrict (exampleTower.D 0) (fun q => (stageZero _).mpr ⟨q,rfl⟩)
  refine RingEquiv.ofBijective f ⟨f.injective,?_⟩
  intro a
  obtain ⟨q,hq⟩ := (stageZero _).mp a.property
  exact ⟨q,Subtype.ext hq⟩

def evalZero : R₀ →+* D₀ :=
  (exampleTower.projection 0).codRestrict (exampleTower.D 0) (exampleTower.at_in 0)
theorem evalSurj : Function.Surjective evalZero := by
  intro a
  exact ⟨⟨a.val,exampleTower.ds 0 a.property⟩,Subtype.ext
    (exampleTower.at_fixed 0 (z := ⟨a.val,exampleTower.ds 0 a.property⟩) a.property)⟩
theorem evalKer : RingHom.ker evalZero = exampleTower.prime 0 := by
  ext x
  exact ⟨fun h => congrArg Subtype.val (show evalZero x = 0 from h),fun h => Subtype.ext h⟩
def quotientQ : ((exampleTower.S 0) ⧸ exampleTower.prime 0) ≃+* ℚ := by
  let e := (RingHom.quotientKerEquivOfSurjective evalSurj).trans stageEquiv.symm
  exact (Ideal.quotEquivOfEq evalKer.symm).trans e


end
end RingResearch.Infinite
universe u v

namespace RingResearch
open _root_.RingResearch.Infinite MulOpposite

attribute [local instance] Infinite.coeffZero Infinite.opNontrivial

theorem paperTwo :
    ∃ (R : Type) (_ : Ring R), Nonempty (Algebra ℚ R) ∧ ProperFinite R ∧ ProperFinite Rᵐᵒᵖ ∧ IsDomain R ∧ IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ ∧
      KrullEq R Ordinal.omega0 R ∧ KrullEq Rᵐᵒᵖ Ordinal.omega0 Rᵐᵒᵖ ∧
      (∀ J : Ideal R, J.IsTwoSided → J ≠ ⊤ → J.IsPrime) ∧
      (∀ I J : Ideal R, I.IsTwoSided → J.IsTwoSided → I * J = I ⊓ J) ∧
      (∀ J : Ideal R, J.IsTwoSided → J ≠ ⊥ →
        ∃ Q : Ideal R, Q.IsTwoSided ∧ Q.IsPrime ∧ ⊥ < Q ∧ Q < J) ∧
      (∀ (M : Type u) [AddCommGroup M] [Module R M] [IsSimpleModule R M],
        ¬ FaithfulSMul R M) ∧
      (∀ (N : Type v) [AddCommGroup N] [Module Rᵐᵒᵖ N] [IsSimpleModule Rᵐᵒᵖ N],
        ¬ FaithfulSMul Rᵐᵒᵖ N) ∧
      ∃ P : ℕ → Ideal R,
        (∀ n, (P n).IsTwoSided ∧ (P n).IsPrime ∧ P n ≠ ⊥) ∧ StrictAnti P ∧
        (∃ _h : (P 0).IsTwoSided, Nonempty ((R ⧸ P 0) ≃+* ℚ)) ∧
        (∀ x, (∀ n, x ∈ P n) → x = 0) ∧
        (∀ J : Ideal R, J.IsTwoSided → J ≠ ⊥ → J ≠ ⊤ → ∃! n, J = P n) ∧
        (∀ n, ∃ (M : Type) (_ : AddCommGroup M) (_ : Module R M),
          IsSimpleModule R M ∧ Module.annihilator R M = P n) ∧
        (∀ n, ∃ (N : Type) (_ : AddCommGroup N) (_ : Module Rᵐᵒᵖ N),
          IsSimpleModule Rᵐᵒᵖ N ∧ ∀ x : R, op x ∈ Module.annihilator Rᵐᵒᵖ N ↔ x ∈ P n) := by
  let r := exampleTower
  have h : r.Local := r.local_of_check system.family.checked
  have nl := r.noether_left h
  have nr := r.noether_right h
  have st : StrictAnti r.prime := strictAnti_nat_of_succ_lt r.descending
  have dl : ExactDev Ordinal.omega0 (Ideal (r.S 0)) :=
    ⟨system.family.upperL, Over.omega st r.completely_prime⟩
  have dr : ExactDev Ordinal.omega0 (Ideal (r.S 0)ᵐᵒᵖ) :=
    ⟨system.family.upperR, lower_op r.two st r.completely_prime⟩
  exact ⟨r.S 0, inferInstance, ⟨rationalAlgebra⟩, properBoth.1, properBoth.2, r.domain, nl, nr, krullEq_iff.mpr dl, krullEq_iff.mpr dr,
    fun J _ pj => r.all_prime J pj, fun I J _ _ => r.product I J,
    fun J _ hj => r.no_smallest J hj,
    fun M _ _ _ => r.ret_pointwise.unfaithful r.ret_ne M,
    fun N _ _ _ => r.ret_pointwise.rev.unfaithful r.ret_op_ne N,
    r.prime, fun i => ⟨r.two i, r.completely_prime i, r.nonzero i⟩, st, ⟨r.two 0,⟨quotientQ⟩⟩, r.vanishes,
    fun J _ hj pj => r.classify J hj pj, r.primitive_left, r.primitive_right⟩

end RingResearch

end

/- General -/
section
/- Generalize the cyclic descent to an arbitrary right ideal L. -/
namespace RingResearch.Infinite.Restrict
open Height Set Order Filter
variable {A : Type} [Ring A] {T S B : Subring A} {X : A} (r : Restrict T S B X)
include r
theorem wideStop {base : AddSubgroup A} (nt : Noeth T base T.toAddSubgroup) (U : AddSubgroup A)
    (w : InWindow T base T.toAddSubgroup U)
    {f : ℕ → AddSubgroup A} (hf : Monotone f) (uf : ∀ i, U ≤ f i)
    (sf : ∀ i, ClosedR S (f i)) (tf : ∀ i, f i ≤ T.toAddSubgroup)
    (wf : ∀ i, ∀ z ∈ f i, z * X ∈ U) : Stops f := by
  let Y := {W : AddSubgroup A // InWindow T base T.toAddSubgroup W}
  have ht : Noeth T base T.toAddSubgroup := nt
  have := ht.wf
  have hw : WellFounded (fun V W : Y => W < V) := wellFounded_gt
  let P (V : Y) := ∀ g : ℕ → AddSubgroup A, Monotone g → (∀ i, V.val ≤ g i) →
    (∀ i, ClosedR S (g i)) → (∀ i, g i ≤ T.toAddSubgroup) →
    (∀ i, ∀ z ∈ g i, z * X ∈ V.val) → Stops g
  suffices all : ∀ V, P V from all ⟨U,w⟩ f hf uf sf tf wf
  intro V
  induction V using hw.induction with
  | h V ih =>
    intro g mg vg sg tg wg
    by_cases ex : ∃ v ∈ T, v * X ∈ V.val ∧ v ∉ V.val
    · obtain ⟨v,vt,hv,nv⟩ := ex
      let L : Y := ⟨V.val ⊔ principal v T,V.property.1.trans le_sup_left,
        sup_le V.property.2.1 (principal_le vt),V.property.2.2.join (closed_princ _ _)⟩
      have vl : V < L := show V.val < L.val from lt_of_le_not_ge le_sup_left
        (fun h => nv (h (AddSubgroup.mem_sup_right (principal_self T))))
      apply stop_sum mg L.val (r.line_stop V.property.2.2 hv mg vg sg wg)
      refine ih L vl _ (fun _ _ h => sup_le_sup (mg h) le_rfl) (fun _ => le_sup_right)
        (fun i => (sg i).join (L.property.2.2.smaller r.st))
        (fun i => sup_le (tg i) L.property.2.1) ?_
      intro i z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hz
      rw [add_mul]
      exact L.val.add_mem (vl.le (wg i x hx)) (L.property.2.2 hy r.xt)
    · refine ⟨0,fun n _ => le_antisymm (mg (Nat.zero_le _)) ?_⟩
      intro z hz
      apply vg 0
      by_contra h
      exact ex ⟨z,tg n hz,wg n z hz,h⟩

theorem generalACC {base : AddSubgroup A} (cl : ClosedR T base) (nt : Noeth T base T.toAddSubgroup) :
    Noeth S base T.toAddSubgroup := by
  intro f hf w
  have mc := (core_mono T).comp hf
  have wc (n) : InWindow T base T.toAddSubgroup (core T (f n)) :=
    ⟨le_core cl (w n).1,(core_le T _).trans (w n).2.1,closed_core _ _⟩
  obtain ⟨d,hd⟩ := nt _ mc wc
  apply stop_tail (d := d)
  refine r.wideStop nt _ (wc d) (fun _ _ h => hf (Nat.add_le_add_left h d))
    (fun n => (core_le T _).trans (hf (Nat.le_add_right d n))) (fun _ => (w _).2.2)
    (fun _ => (w _).2.1) ?_
  intro i z hz
  have he : core T (f d) = core T (f (d+i)) := hd _ (Nat.le_add_right d i)
  rw [he]
  intro y hy
  rw [mul_assoc]
  exact (w _).2.2 hz (r.inside (in_principal.mpr ⟨_,hy,rfl⟩))


variable {b n : ℕ} (d : Dim B ⊥ B.toAddSubgroup b)
include d
theorem wideDim {base : AddSubgroup A} (nt : Noeth T base T.toAddSubgroup) {U V : AddSubgroup A}
    (w : InWindow T base T.toAddSubgroup U)
    (vt : V ≤ T.toAddSubgroup) (kv : ∀ z ∈ V, z * X ∈ U) : Dim S U V b := by
  let Y := Win T base T.toAddSubgroup
  have ht : Noeth T base T.toAddSubgroup := nt
  have := ht.wf
  have hw : WellFounded (fun L M : Y => M < L) := wellFounded_gt
  let P (M : Y) := ∀ W : AddSubgroup A, W ≤ T.toAddSubgroup →
    (∀ z ∈ W, z * X ∈ M.val) → Dim S M.val W b
  suffices all : ∀ M, P M from all ⟨U,w⟩ V vt kv
  intro M
  induction M using hw.induction with
  | h M ih =>
    intro W wt kw
    by_cases sub : W ≤ M.val
    · exact (Dim.same S M.val b).transfer le_rfl sub
    obtain ⟨v,vw,nv⟩ := Set.not_subset.mp sub
    let L : Y := ⟨M.val ⊔ principal v T,M.property.1.trans le_sup_left,
      sup_le M.property.2.1 (principal_le (wt vw)),M.property.2.2.join (closed_princ _ _)⟩
    have ml : M.val ≤ L.val := le_sup_left
    have lt : M < L := lt_of_le_not_ge ml (fun h => nv
      (h (show v ∈ L.val from AddSubgroup.mem_sup_right (principal_self T))))
    refine Dim.split (L.property.2.2.smaller r.st) ?_ ?_
    · rw [inf_eq_left.mpr ml]
      exact r.line_dim d M.property.2.2 (kw v vw) (fun z hz => kw z hz.1) inf_le_right
    · rw [sup_eq_right.mpr ml]
      refine ih L lt _ (sup_le wt L.property.2.1) ?_
      intro z hz
      obtain ⟨u,hu,t,ht,rfl⟩ := AddSubgroup.mem_sup.mp hz
      rw [add_mul]
      exact L.val.add_mem (ml (kw _ hu)) (L.property.2.2 ht r.xt)


variable {base : AddSubgroup A} (nt : Noeth T base T.toAddSubgroup)
include nt
theorem generalBound {U V : AddSubgroup A}
    (u : InWindow T base T.toAddSubgroup U)
    (vt : V ≤ T.toAddSubgroup) (h : Dim T U V n) :
    Dim S U V (b+n+1) := by
  induction n generalizing U V with
  | _ =>
    unfold Dim
    rw [Nat.cast_succ,← succ_eq_add_one]
    apply dev_iff.mpr
    intro f hf
    let g (i : ℕ) : Win T U V := ⟨core T (f i).val,le_core u.2.2 (f i).property.1,
      (core_le T _).trans (f i).property.2.1,closed_core _ _⟩
    have mg : Antitone g := fun _ _ le => core_mono T (show (f _).val ≤ (f _).val from hf le)
    apply (dev_iff.mp h g mg).mono
    intro i hi
    rw [below_succ_iff]
    apply Dim.to_icc
    let lo := (f (i+1)).val
    let up := (f i).val
    let L := (g (i+1)).val
    let H := (g i).val
    have low : L ≤ lo := core_le T _
    have high : H ≤ up := core_le T _
    have lh : L ≤ H := mg i.le_succ
    have uh : InWindow T base T.toAddSubgroup H :=
      ⟨u.1.trans (g i).property.1,(g i).property.2.1.trans vt,(g i).property.2.2⟩
    have hu : Dim S H up b := by
      apply r.wideDim d nt uh ((f i).property.2.1.trans vt)
      intro z hz y hy
      rw [mul_assoc]
      exact (f i).property.2.2 hz (r.inside (in_principal.mpr ⟨y,hy,rfl⟩))
    apply Dim.split (uh.2.2.smaller r.st)
    · refine Dim.transfer (U := L) (V := H) ?_ (le_inf low lh) inf_le_right
      first
      | rw [Nat.cast_succ,← succ_eq_add_one,below_succ_iff] at hi
        rename_i k ih
        exact ih (U := L) (V := H)
          ⟨u.1.trans (g (i+1)).property.1,(g (i+1)).property.2.1.trans vt,(g (i+1)).property.2.2⟩
          uh.2.1 (Dim.from_icc hi)
      | rw [Nat.cast_zero] at hi
        have ss : Subsingleton (Icc (g (i+1)) (g i)) :=
          hi.resolve_right (fun ⟨_,e,_⟩ => not_lt_zero e)
        have eq : L = H := congrArg (fun z : Icc (g (i+1)) (g i) => z.val.val)
          (ss.elim ⟨g (i+1),le_rfl,lh⟩ ⟨g i,lh,le_rfl⟩)
        rw [eq]
        exact Dim.same S H _
    · apply Dim.transfer (U := H) (V := up) _ le_sup_right (sup_le le_rfl high)
      exact hu.mono (by omega)




end RingResearch.Infinite.Restrict
end

/- Windows -/
section
namespace RingResearch.Infinite.Extension
open MulOpposite Set
variable {A M : Type} [Ring A] [AddCommGroup M] [Module Aᵐᵒᵖ M]
  {S B : Subring A} [Module Sᵐᵒᵖ M]
  (act : ∀ (s : S) (x : M), op s • x = op s.val • x)
  (U : Submodule Aᵐᵒᵖ M) (v : M)

def ev : A →+ M where
  toFun a := op a • v
  map_zero' := by simp
  map_add' := by intros; simp [add_smul]
theorem evmul (a b : A) : ev (A := A) v (a*b) = op b • ev (A := A) v a := by
  change op (a*b) • v = op b • op a • v
  rw [op_mul,mul_smul]
def base : AddSubgroup A := U.toAddSubgroup.comap (ev (A := A) v)
theorem closed : ClosedR (⊤ : Subring A) (base U v) := by
  intro x hx y _
  change ev (A := A) v (x*y) ∈ U
  rw [evmul]
  exact U.smul_mem _ hx
abbrev W (S : Subring A) := Win S (base U v) (⊤ : Subring A).toAddSubgroup

def image (L : W U v ⊤) : Submodule Aᵐᵒᵖ M :=
  { U.toAddSubgroup ⊔ L.val.map (ev (A := A) v) with
    smul_mem' := by
      intro a x hx
      obtain ⟨u,hu,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hx
      obtain ⟨b,hb,rfl⟩ := AddSubgroup.mem_map.mp hy
      rw [smul_add]
      exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (U.smul_mem _ hu))
        (AddSubgroup.mem_sup_right (AddSubgroup.mem_map.mpr
          ⟨b*a.unop,L.property.2.2 hb (show a.unop ∈ (⊤ : Subring A) from trivial),evmul v _ _⟩)) }

def imageEmb : W U v ⊤ ↪o Submodule Aᵐᵒᵖ M := by
  refine OrderEmbedding.ofMapLEIff (image U v) ?_
  intro L Y
  constructor
  · intro le a ha
    have h := le (show ev (A := A) v a ∈ image U v L from AddSubgroup.mem_sup_right
      (AddSubgroup.mem_map.mpr ⟨a,ha,rfl⟩))
    obtain ⟨u,hu,z,hz,eq⟩ := AddSubgroup.mem_sup.mp h
    obtain ⟨b,hb,rfl⟩ := AddSubgroup.mem_map.mp hz
    have h' : a-b ∈ base U v := by
      change ev (A := A) v (a-b) ∈ U
      rwa [map_sub,← eq,add_sub_cancel_right]
    simpa using Y.val.add_mem (Y.property.1 h') hb
  · exact fun le => show U.toAddSubgroup ⊔ L.val.map (ev (A := A) v) ≤
      U.toAddSubgroup ⊔ Y.val.map (ev (A := A) v) from sup_le_sup le_rfl (AddSubgroup.map_mono le)

def nextSub : Submodule Aᵐᵒᵖ M := image U v ⟨⊤,le_top,le_refl _,fun _ _ _ _ => trivial⟩
theorem larger (h : v ∉ U) : U < nextSub U v := by
  refine lt_of_le_not_ge ?_ ?_
  · exact (show U.toAddSubgroup ≤ U.toAddSubgroup ⊔ (⊤ : AddSubgroup A).map (ev v) from le_sup_left)
  intro le
  apply h
  apply le
  exact AddSubgroup.mem_sup_right (AddSubgroup.mem_map.mpr ⟨1,trivial,by simp [ev]⟩)

def res (a : ∀ (s : S) (x : M), op s • x = op s.val • x) (Z : Submodule Aᵐᵒᵖ M) :
    Submodule Sᵐᵒᵖ M :=
  { Z.toAddSubgroup with
    smul_mem' := by
      intro s x hx
      rw [← op_unop s,a]
      exact Z.smul_mem _ hx }

def preEmb : Icc (res act U) (res act (nextSub U v)) ↪o W U v S := by
  let f (L : Icc (res act U) (res act (nextSub U v))) : W U v S :=
    ⟨L.val.toAddSubgroup.comap (ev (A := A) v),fun _ h => L.property.1 h,fun _ _ => trivial,by
      intro a ha b hb
      change ev (A := A) v (a*b) ∈ L.val
      rw [evmul,← act ⟨b,hb⟩]
      exact L.val.smul_mem _ ha⟩
  refine OrderEmbedding.ofMapLEIff f ?_
  intro L Y
  constructor
  · intro le x hx
    obtain ⟨u,hu,z,hz,eq⟩ := AddSubgroup.mem_sup.mp (L.property.2 hx)
    obtain ⟨b,_,rfl⟩ := AddSubgroup.mem_map.mp hz
    have hb : b ∈ (f L).val := by
      change ev (A := A) v b ∈ L.val
      rw [← eq] at hx
      simpa using L.val.sub_mem hx (L.property.1 hu)
    rw [← eq]
    exact Y.val.add_mem (Y.property.1 hu) (le hb)
  · exact fun le _ h => le h

end RingResearch.Infinite.Extension
end

/- Restrict -/
section
namespace RingResearch.Infinite.Extension
open MulOpposite Set
variable {A M : Type} [Ring A] [AddCommGroup M] [Module Aᵐᵒᵖ M]
  {S B : Subring A} [Module Sᵐᵒᵖ M]
  (act : ∀ (s : S) (x : M), op s • x = op s.val • x)
  (U : Submodule Aᵐᵒᵖ M) (v : M)

def Good (D : Prop) (n : ℕ) (Y : Type) [PartialOrder Y] :=
  WellFoundedGT Y ∧ (D → Dev (n : Ord) Y)
variable {D : Prop} {n : ℕ}
theorem Good.pull {Y Z : Type} [PartialOrder Y] [PartialOrder Z] (h : Good D n Z)
    (f : Y ↪o Z) : Good D n Y := by
  have := h.1
  exact ⟨f.wellFoundedGT,fun d => (h.2 d).pull f⟩

theorem join {Y : Type} [AddCommGroup Y] {C : Type} [Ring C] [Module C Y]
    {L V : Submodule C Y} (le : L ≤ V)
    (l : Good D n (Icc L V)) (h : Good D n (Ici V)) : Good D n (Ici L) := by
  let f (W : Ici L) : Icc L V × Ici V :=
    (⟨W.val ⊓ V,le_inf W.property le,inf_le_right⟩,⟨W.val ⊔ V,show V ≤ W.val ⊔ V from le_sup_right⟩)
  have st : StrictMono f := by
    intro a b lt
    refine lt_of_le_not_ge ⟨inf_le_inf (show a.val ≤ b.val from lt.le) le_rfl,
      sup_le_sup (show a.val ≤ b.val from lt.le) le_rfl⟩ ?_
    intro t
    apply lt.not_ge
    intro x hx
    obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp (t.2 (Submodule.mem_sup_left hx))
    rw [← he] at hx ⊢
    have hb : z ∈ b.val := by simpa using b.val.sub_mem hx (lt.le hy)
    exact a.val.add_mem hy (t.1 (show z ∈ b.val ⊓ V from ⟨hb,hz⟩)).1
  have := l.1
  have := h.1
  exact ⟨st.wellFoundedGT,fun d => ((l.2 d).prod (h.2 d)).pullStrict st⟩

variable {X : A} (r : Restrict ⊤ S B X)
include r act in
theorem anyModule (nt : IsNoetherian Aᵐᵒᵖ M) (b k : ℕ) :
    IsNoetherian Sᵐᵒᵖ M ∧
    (Dim B ⊥ B.toAddSubgroup b → KrullLE Aᵐᵒᵖ k M → KrullLE Sᵐᵒᵖ ((b+k+1 : ℕ) : Ord) M) := by
  rw [isNoetherian_iff] at nt ⊢
  let D := Dim B ⊥ B.toAddSubgroup b ∧ KrullLE Aᵐᵒᵖ k M
  have all (L : Submodule Aᵐᵒᵖ M) : Good D (b+k+1) (Ici (res act L)) := by
    induction L using (wellFounded_gt (α := Submodule Aᵐᵒᵖ M)).induction with
    | h L ih =>
      by_cases he : L = ⊤
      · subst L
        have ss : Subsingleton (Ici (res act (⊤ : Submodule Aᵐᵒᵖ M))) := by
          change Subsingleton (Ici (⊤ : Submodule Sᵐᵒᵖ M))
          exact ⟨fun a b => Subtype.ext ((top_unique a.property).trans (top_unique b.property).symm)⟩
        exact ⟨inferInstance,fun _ => dev_subsingleton _ _⟩
      obtain ⟨v,_,hv⟩ := Set.not_subset.mp (lt_top_iff_ne_top.mpr he).not_ge
      have lt := larger L v hv
      refine join (show res act L ≤ res act (nextSub L v) from lt.le) ?_ (ih _ lt)
      have wt := (imageEmb L v).wellFoundedGT
      have nc : Noeth ⊤ (base L v) (⊤ : Subring A).toAddSubgroup := by
        intro f mf wf
        let g : ℕ →o W L v ⊤ := ⟨fun i => ⟨f i,wf i⟩,fun _ _ h => mf h⟩
        obtain ⟨i,hi⟩ := wellFoundedGT_iff_monotone_chain_condition.mp wt g
        exact ⟨i,fun j hj => congrArg Subtype.val (hi j hj)⟩
      apply Good.pull _ (preEmb act L v)
      refine ⟨(r.generalACC (closed L v) nc).wf,?_⟩
      rintro ⟨db,dk⟩
      exact r.generalBound db nc ⟨le_rfl,fun _ _ => trivial,closed L v⟩ le_rfl
        ((krullLE_iff.mp dk).pull (imageEmb L v))
  let e : Submodule Sᵐᵒᵖ M ↪o Ici (res act (⊥ : Submodule Aᵐᵒᵖ M)) :=
    OrderEmbedding.ofMapLEIff (fun z => ⟨z,show (⊥ : Submodule Sᵐᵒᵖ M) ≤ z from bot_le⟩)
      (fun _ _ => Iff.rfl)
  have out := (all ⊥).pull e
  exact ⟨out.1,fun db dk => krullLE_iff.mpr (out.2 ⟨db,dk⟩)⟩

def rightEmb (B : Subring A) : Rights B ↪o Ideal Bᵐᵒᵖ := by
  let f (W : Rights B) : Ideal Bᵐᵒᵖ :=
    { carrier := {x | x.unop.val ∈ W.val}
      zero_mem' := W.val.zero_mem
      add_mem' := fun hx hy => W.val.add_mem hx hy
      smul_mem' := fun a _ hx => W.property.2.2 hx a.unop.property }
  refine OrderEmbedding.ofMapLEIff f ?_
  intro L V
  exact ⟨fun le a ha => le (show op (⟨a,L.property.2.1 ha⟩ : B) ∈ f L from ha),fun le _ h => le h⟩

include act in
theorem restriction (bs : B ≤ S) (x : A) (xs : ∀ t, x*t ∈ S)
    (nb : IsNoetherianRing Bᵐᵒᵖ)
    (kernel : ∀ I : Ideal Aᵐᵒᵖ, op x ∈ I → ∀ y : A, op (y*x) ∈ I → ∃ b ∈ B, op (y-b) ∈ I)
    (nt : IsNoetherian Aᵐᵒᵖ M) (b k : ℕ) :
    IsNoetherian Sᵐᵒᵖ M ∧
    (KrullLE Bᵐᵒᵖ b Bᵐᵒᵖ → KrullLE Aᵐᵒᵖ k M → KrullLE Sᵐᵒᵖ ((b+k+1 : ℕ) : Ord) M) := by
  have reg : Regular B := by
    rw [isNoetherianRing_iff,isNoetherian_iff] at nb
    have wf := (rightEmb B).wellFoundedGT
    intro f mf w
    let g : ℕ →o Rights B := ⟨fun i => ⟨f i,w i⟩,fun _ _ h => mf h⟩
    obtain ⟨i,hi⟩ := wellFoundedGT_iff_monotone_chain_condition.mp wf g
    exact ⟨i,fun j hj => congrArg Subtype.val (hi j hj)⟩
  have hyp : Restrict ⊤ S B x := by
    refine ⟨bs,le_top,trivial,?_,reg,?_⟩
    · intro z hz
      obtain ⟨a,_,rfl⟩ := in_principal.mp hz
      exact xs a
    intro U hu hx z _ hz
    let I : Ideal Aᵐᵒᵖ :=
      { carrier := {a | a.unop ∈ U}
        zero_mem' := U.zero_mem
        add_mem' := fun h g => U.add_mem h g
        smul_mem' := fun a _ h => hu h (show a.unop ∈ (⊤ : Subring A) from trivial) }
    exact kernel I hx z hz
  have out := anyModule act hyp nt b k
  exact ⟨out.1,fun db => out.2 ((krullLE_iff.mp db).pull (rightEmb B))⟩

end RingResearch.Infinite.Extension
end

/- Spectrum -/
section
namespace RingResearch.Height.Nagata
open MvPolynomial
local notation "τ" => σ u u_ne
variable {T : Type} [Ring T] (E : Poly τ T) (S : Separates K τ)
local notation "R" => E.small S
local notation "P" => RingHom.ker (E.aug S)

theorem avoid (J : Ideal T) (hp : Ordinary J) : E.w ∉ J := by
  have := hp.1
  intro hw
  obtain ⟨y,v,hy,_,hi,he⟩ := variable_exists E J hp.2.1
  have hv : v - 1 ≠ 0 := sub_ne_zero.mpr fun h => by
    have h' : v^1 = v^0 := by simp [h]
    exact one_ne_zero (hi h')
  apply hy
  have h := J.sub_mem (J.mul_mem_right (E.C y) hw) (J.mul_mem_left (E.C (τ y)) hw)
  rw [Poly.w,sub_mul,mul_sub,one_mul,mul_one,E.XC,sub_sub_sub_cancel_left,he,map_mul] at h
  have z := (isUnit_iff_ne_zero.mpr hv).map (E.C.comp (algebraMap K (H K)))
  rw [RingHom.comp_apply,map_sub,map_one,map_sub,map_one] at z
  obtain ⟨b,hb⟩ := z.exists_left_inv
  rw [← one_mul (E.C y),← hb,mul_assoc,sub_mul,one_mul]
  exact J.mul_mem_left b h

theorem back (J : Ideal T) (hp : Ordinary J) :
    E.bridge S (J.comap (E.small S).subtype) = J := by
  have := hp.1
  apply le_antisymm
  · intro x hx
    have h : E.w * (1*x*1) ∈ J := hx 1 1
    rw [one_mul,mul_one] at h
    exact ((ordinary_complete E J hp).mem_or_mem h).resolve_left (avoid E J hp)
  · exact fun x hx s t => J.mul_mem_left _ (J.mul_mem_right t (J.mul_mem_left s hx))

theorem contractGood (J : Ideal T) (hp : Ordinary J) :
    Ordinary (J.comap (E.small S).subtype) ∧ J.comap (E.small S).subtype ≠ P := by
  have := hp.1
  have := ordinary_complete E J hp
  refine ⟨ordinary_of_complete inferInstance (Ideal.comap_isPrime _ _),fun e => ?_⟩
  have h := E.w_in_ker S 1
  rw [← e] at h
  change E.w * 1 ∈ J at h
  exact avoid E J hp (by simpa using h)

theorem forth (Q : Ideal R) (hq : Ordinary Q) (hne : Q ≠ P) :
    (E.bridge S Q).comap (E.small S).subtype = Q := by
  have h := E.bridge_prime S Q hq hne
  apply le_antisymm (fun q => E.bridge_contract S Q hq hne q)
  intro q hq'
  have hm := (E.bridge_iff S Q hq hne q).mp hq' 1
  rw [mul_one] at hm
  exact ((ordinary_complete E _ h).mem_or_mem hm).resolve_right (avoid E _ h)

noncomputable def specIso : {J : Ideal T // Ordinary J} ≃o {Q : Ideal R // Ordinary Q ∧ Q ≠ P} where
  toFun J := ⟨J.val.comap (E.small S).subtype,contractGood E S _ J.property⟩
  invFun Q := ⟨E.bridge S Q.val,E.bridge_prime S _ Q.property.1 Q.property.2⟩
  left_inv J := Subtype.ext (back E S _ J.property)
  right_inv Q := Subtype.ext (forth E S _ Q.property.1 Q.property.2)
  map_rel_iff' := by
    intro J L
    constructor
    · intro h
      change J.val ≤ L.val
      rw [← back E S _ J.property,← back E S _ L.property]
      exact E.bridge_mono S h
    · exact fun h _ hx => h hx

end RingResearch.Height.Nagata
end

/- Coords -/
section
noncomputable section
namespace RingResearch.Height.Nagata
open MvPolynomial
local notation "τ" => σ u u_ne

def Valid (F : Finset Idx) := ∃ n : ℕ, ∀ i ∈ F, i.1 = n
def eraseF (F : Finset Idx) : B K →ₐ[K] B K := aeval (fun i => if i ∈ F then 0 else X i)
variable (F : Finset Idx)
theorem eraseX (i : Idx) : eraseF F (X i) = if i ∈ F then 0 else X i := by
  rw [eraseF,aeval_X]
theorem eraseC (a : K) : eraseF F (C a) = C a := by rw [eraseF,aeval_C]; rfl
def evalF : B K →+* FractionRing (B K) := (algebraMap _ _).comp (eraseF F).toRingHom
theorem evalZero (f : B K) : evalF F f = 0 ↔ eraseF F f = 0 :=
  map_eq_zero_iff (algebraMap (B K) (FractionRing (B K))) (IsFractionRing.injective _ _)
variable {F} (hf : Valid F)
include hf in
theorem evalUnit (s : S K) : IsUnit (evalF F s.val) := by
  rw [isUnit_iff_ne_zero,ne_eq,evalZero]
  obtain ⟨n,hn⟩ := hf
  have hh : (drop n n).comp (eraseF F) = drop n n := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,eraseX]
    split
    · next hi =>
      rw [map_zero,drop_x,ite_eq_left ⟨hn i hi,(hn i hi) ▸ i.2.isLt⟩]
    · rfl
  intro hz
  apply s.property n
  rw [← hh,AlgHom.comp_apply,hz,map_zero]
def kernelF (h : Valid F) : Ideal (H K) := RingHom.ker (IsLocalization.lift (S := H K) (evalUnit h))
theorem inF (h : Valid F) (f : B K) : inc f ∈ kernelF h ↔ eraseF F f = 0 := by
  rw [kernelF,RingHom.mem_ker,inc,IsLocalization.lift_eq,evalZero]
theorem inX (h : Valid F) (i : Idx) : inc (X i) ∈ kernelF h ↔ i ∈ F := by
  rw [inF,eraseX]
  split <;> simp_all [X_ne_zero]

theorem minimalF (h : Valid F) (I : Ideal (H K)) :
    kernelF h ≤ I ↔ ∀ i ∈ F, inc (X i) ∈ I := by
  refine ⟨fun le i hi => le ((inX h i).mpr hi),?_⟩
  intro hi x hx
  obtain ⟨f,s,hs⟩ := denom x
  have hz := (inF h f).mp (hs ▸ (kernelF h).mul_mem_right (inc s.val) hx)
  have eq : inc f - inc (eraseF F f) ∈ I := by
    clear hz hs
    induction f using MvPolynomial.induction_on with
    | C a => rw [eraseC,sub_self]; exact I.zero_mem
    | add p q hp hq =>
      rw [map_add,map_add,map_add,add_sub_add_comm]
      exact I.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul,map_mul,eraseX]
      split
      · next h' =>
        rw [mul_zero,map_zero,sub_zero]
        exact I.mul_mem_left _ (hi _ h')
      · rw [map_mul,← sub_mul]; exact I.mul_mem_right _ hp
  rw [hz,map_zero,sub_zero,← hs,mul_comm] at eq
  exact cancel_unit I (unit s) eq

theorem invF (h : Valid F) : Invariant τ (kernelF h) := by
  have eq : (eraseF F).comp (scale u) = (scale u).comp (eraseF F) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,scale_x,map_mul,eraseC,eraseX]
    split
    · rw [mul_zero,map_zero]
    · rw [scale_x]
  intro x
  obtain ⟨f,s,hs⟩ := denom x
  have he := congrArg τ hs
  rw [map_mul,act u u_ne f] at he
  have m {z a : H K} {p : B K} (hu : IsUnit a) (hp : z*a = inc p) :
      z ∈ kernelF h ↔ eraseF F p = 0 := by
    rw [← inF h,← hp,mul_comm]
    exact ⟨(kernelF h).mul_mem_left _,cancel_unit _ hu⟩
  have ec : eraseF F (aut u u_ne f) = aut u u_ne (eraseF F f) := DFunLike.congr_fun eq f
  rw [m ((unit s).map τ) he,m (unit s) hs,ec,map_eq_zero_iff _ (aut u u_ne).injective]



end RingResearch.Height.Nagata
end
end

/- Classify -/
section
noncomputable section
namespace RingResearch.Height.Nagata
open MvPolynomial
local notation "τ" => σ u u_ne

theorem validVars (I : Ideal (H K)) (hp : I.IsPrime) :
    ∃ F : Finset Idx, Valid F ∧ ∀ i : Idx, i ∈ F ↔ inc (X i) ∈ I := by
  classical
  by_cases ex : ∃ i : Idx, inc (X i) ∈ I
  · obtain ⟨a,ha⟩ := ex
    have same (i : Idx) (hi : inc (X i) ∈ I) : i.1 = a.1 := by
      by_contra h
      have cover (n : ℕ) : drop n n (X i : B K) = X i ∨ drop n n (X a : B K) = X a := by
        rw [drop_x,drop_x]
        by_cases e : i.1 = n
        · exact .inr (ite_eq_right fun he => h (e.trans he.1.symm))
        · exact .inl (ite_eq_right fun he => e he.1)
      obtain ⟨t,ht⟩ := fresh _ _ (X_ne_zero a) (X_ne_zero i) cover
      apply hp.ne_top
      apply I.eq_top_of_isUnit_mem _ (unit ⟨_,ht⟩)
      change inc (X i + X a * t) ∈ I
      rw [map_add,map_mul]
      exact I.add_mem hi (I.mul_mem_right _ ha)
    have fin : {i : Idx | inc (X i) ∈ I}.Finite := by
      apply (Set.finite_range (fun j : Fin a.1 => (⟨a.1,j⟩ : Idx))).subset
      rintro ⟨n,j⟩ hj
      have e : n = a.1 := same _ hj
      subst n
      exact ⟨j,rfl⟩
    exact ⟨fin.toFinset,⟨a.1,fun i h => same i (fin.mem_toFinset.mp h)⟩,fun i => fin.mem_toFinset⟩
  · exact ⟨∅,⟨1,by simp⟩,fun i => iff_of_false (Finset.notMem_empty _) (fun h => ex ⟨i,h⟩)⟩

theorem invClass (I : Ideal (H K)) (hp : I.IsPrime) (hi : Invariant τ I) :
    ∃ F : Finset Idx, ∃ h : Valid F, I = kernelF h := by
  classical
  obtain ⟨F,h,hf⟩ := validVars I hp
  refine ⟨F,h,le_antisymm ?_ ((minimalF h I).mpr fun i => (hf i).mp)⟩
  intro x hx
  obtain ⟨f,s,hs⟩ := denom x
  have hn : inc f ∈ I := hs ▸ I.mul_mem_right (inc s.val) hx
  apply cancel_unit _ (unit s)
  rw [mul_comm,hs,← repr f f.support (by rfl)]
  apply Ideal.sum_mem
  intro d hd
  apply Ideal.mul_mem_left
  have hm := isolate_mono I hi f hn d hd
  rw [mono,monomial_eq,map_one,one_mul,Finsupp.prod,map_prod] at hm ⊢
  obtain ⟨i,hi',he⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
  rw [map_pow] at he
  have hp' : (kernelF h).IsPrime := RingHom.ker_isPrime _
  apply Ideal.IsPrime.prod_mem_iff.mpr
  refine ⟨i,hi',?_⟩
  rw [map_pow]
  exact Ideal.pow_mem_of_mem _ ((inX h i).mpr ((hf i).mpr (hp.mem_of_pow_mem _ he)))
    _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi'))

end RingResearch.Height.Nagata
end
end

/- Families -/
section
noncomputable section
namespace RingResearch.Height.Nagata
open MvPolynomial
local notation "τ" => σ u u_ne
variable {T : Type} [Ring T] (E : Poly τ T) (S : Separates K τ)
local notation "R" => E.small S
local notation "P" => RingHom.ker (E.aug S)
variable {F G : Finset Idx} (f : Valid F) (g : Valid G) (p q : Ideal (H K))

def zeroMap : T →+* H K where
  toFun := E.coeff 0
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by rw [← E.one,E.same]
  map_mul' x y := by simp [E.convolution]

def low (h : Valid F) := E.extIdeal (kernelF h) (invF h)
def high (p : Ideal (H K)) := p.comap (zeroMap E)
def pull (J : Ideal T) := J.comap (E.small S).subtype
theorem loOrd (h : Valid F) : Ordinary (low E h) :=
  ordinary_of_complete (by unfold low; infer_instance) (E.ext_prime _ (RingHom.ker_isPrime _))
theorem hiOrd (hp : p.IsPrime) : Ordinary (high E p) :=
  ordinary_of_complete (by unfold high; infer_instance) (Ideal.comap_isPrime _ _)
theorem xhi : E.X ∈ high E p := by
  change E.coeff 0 E.X ∈ p
  rw [← mul_one E.X,E.coeff_X_zero]
  exact p.zero_mem
theorem xlo (h : Valid F) : E.X ∉ low E h := by
  intro hx
  have he : E.coeff 1 (E.term 1 1) ∈ kernelF h := hx 1
  rw [E.same] at he
  have h' : (kernelF h).IsPrime := RingHom.ker_isPrime _
  exact h'.ne_top ((kernelF h).eq_top_of_isUnit_mem he isUnit_one)
theorem lowLe (h : Valid F) (k : Valid G) : low E h ≤ low E k ↔ F ⊆ G := by
  have m : kernelF h ≤ kernelF k ↔ F ⊆ G := by
    rw [minimalF]
    exact ⟨fun hi i hi' => (inX k i).mp (hi i hi'),fun hi i hi' => (inX k i).mpr (hi hi')⟩
  exact ⟨fun le => m.mp fun a ha => (E.const_mem _ _ _).mp (le ((E.const_mem _ _ a).mpr ha)),
    fun le _ hx i => m.mpr le (hx i)⟩
theorem highLe : high E p ≤ high E q ↔ p ≤ q := by
  refine ⟨fun le a ha => ?_,fun le => Ideal.comap_mono le⟩
  have h : E.coeff 0 (E.term 0 a) ∈ p := by rwa [E.same]
  have h' : E.coeff 0 (E.term 0 a) ∈ q := le h
  rwa [E.same] at h'
theorem crossLe (h : Valid F) : low E h ≤ high E p ↔ kernelF h ≤ p := by
  refine ⟨fun le a ha => ?_,fun le _ hx => le (hx 0)⟩
  have h' : E.coeff 0 (E.term 0 a) ∈ p := le ((E.const_mem _ _ _).mpr ha)
  rwa [E.same] at h'
theorem noCross (h : Valid F) : ¬ high E p ≤ low E h := fun le => xlo E h (le (xhi E p))

theorem exhaust (J : Ideal T) (hj : Ordinary J) :
    (∃ F, ∃ h : Valid F, J = low E h) ∨ (∃ p, p.IsPrime ∧ J = high E p) := by
  by_cases hx : E.X ∈ J
  · have := hj.1
    exact .inr ⟨_,ordinary_comap E J hj,Ideal.ext fun x => E.mem_iff_of_X J hx x⟩
  obtain ⟨hi,he⟩ := ext_description E J hj hx
  obtain ⟨F,h,eq⟩ := invClass _ (ordinary_comap E J hj) hi
  exact .inl ⟨F,h,he.trans (by unfold low; congr 1)⟩

theorem pullLe {J L : Ideal T} (hj : Ordinary J) (hl : Ordinary L) :
    pull E S J ≤ pull E S L ↔ J ≤ L :=
  (specIso E S).le_iff_le (x := ⟨J,hj⟩) (y := ⟨L,hl⟩)

theorem classifyR (Q : Ideal R) (hq : Ordinary Q) (ne : Q ≠ P) :
    (∃ F, ∃ h : Valid F, Q = pull E S (low E h)) ∨
    (∃ p, p.IsPrime ∧ Q = pull E S (high E p)) := by
  have eq : Q = pull E S (E.bridge S Q) := (forth E S Q hq ne).symm
  rcases exhaust E _ (E.bridge_prime S Q hq ne) with ⟨F,h,e⟩|⟨p,h,e⟩
  · exact .inl ⟨F,h,eq.trans (congrArg _ e)⟩
  · exact .inr ⟨p,h,eq.trans (congrArg _ e)⟩
theorem below (h : Valid F) : pull E S (low E h) < P :=
  E.cut_below S (invF h) (RingHom.ker_isPrime _)
theorem incomparable (hp : p.IsPrime) : ¬ P ≤ pull E S (high E p) ∧ ¬ pull E S (high E p) ≤ P := by
  have hc := contractGood E S _ (hiOrd E p hp)
  refine ⟨fun le => hc.2 ((RingHom.ker_isMaximal_of_surjective _ (E.aug_surj S)).eq_of_le hc.1.2.1 le).symm,?_⟩
  intro le
  let x : E.small S := E.front S 1 + 1
  have hx : x.val = E.X := by change E.w * 1 + 1 = _; rw [Poly.w,mul_one,sub_add_cancel]
  have hh : x.val ∈ high E p := hx.symm ▸ xhi E p
  have hz : E.aug S x = 0 := le hh
  have hw : E.aug S (E.front S 1) = 0 := E.w_in_ker S 1
  simp [x,hw] at hz

end RingResearch.Height.Nagata
end
end

/- Heights -/
section
noncomputable section
namespace RingResearch.Height.Nagata
open MvPolynomial
local notation "τ" => σ u u_ne
variable {T : Type} [Ring T] (E : Poly τ T) (S : Separates K τ)
local notation "R" => E.small S
local notation "P" => RingHom.ker (E.aug S)
variable {F G : Finset Idx} (f : Valid F) (g : Valid G) (p q : Ideal (H K))


/-- A chain of n strict inclusions of ordinary primes ending at J. -/
def reaches {A : Type} [Ring A] (J : Ideal A) : ℕ → Prop
  | 0 => Ordinary J
  | n+1 => Ordinary J ∧ ∃ I, I < J ∧ reaches I n
theorem isOrd {A : Type} [Ring A] {J : Ideal A} {n : ℕ} (h : reaches J n) : Ordinary J := by
  cases n with
  | zero => exact h
  | succ => exact h.1

theorem transport (J : Ideal T) (hj : Ordinary J) (n : ℕ) :
    reaches (pull E S J) n ↔ reaches J n := by
  induction n generalizing J with
  | zero => exact iff_of_true (contractGood E S J hj).1 hj
  | succ n ih =>
    have hg := contractGood E S J hj
    constructor
    · rintro ⟨_,I,lt,h⟩
      have ne : I ≠ P := by
        intro e
        apply hg.2
        exact ((RingHom.ker_isMaximal_of_surjective _ (E.aug_surj S)).eq_of_le hg.1.2.1 (e ▸ lt.le)).symm
      have hi := E.bridge_prime S I (isOrd h) ne
      have eq : pull E S (E.bridge S I) = I := forth E S I (isOrd h) ne
      refine ⟨hj,_,?_,(ih _ hi).mp (by rwa [eq])⟩
      rw [lt_iff_le_not_ge,← pullLe E S hi hj,← pullLe E S hj hi,eq,← lt_iff_le_not_ge]
      exact lt
    · rintro ⟨_,I,lt,h⟩
      have hi := isOrd h
      refine ⟨hg.1,_,?_,(ih I hi).mpr h⟩
      rwa [lt_iff_le_not_ge,pullLe E S hi hj,pullLe E S hj hi,← lt_iff_le_not_ge]

theorem lowHt (n : ℕ) {F : Finset Idx} (h : Valid F) :
    reaches (low E h) n ↔ n ≤ F.card := by
  classical
  induction n generalizing F with
  | zero => exact iff_of_true (loOrd E h) (Nat.zero_le _)
  | succ n ih =>
    constructor
    · rintro ⟨_,I,lt,a⟩
      rcases exhaust E I (isOrd a) with ⟨G,g,rfl⟩|⟨p,_,rfl⟩
      · rw [lt_iff_le_not_ge,lowLe,lowLe] at lt
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ((ih g).mp a) (Finset.card_lt_card lt))
      · exact (noCross E p h lt.le).elim
    · intro hn
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
      have g : Valid (F.erase i) := by
        obtain ⟨m,hm⟩ := h
        exact ⟨m,fun j hj => hm _ (Finset.mem_of_mem_erase hj)⟩
      refine ⟨loOrd E h,_,?_,(ih g).mpr (by rw [Finset.card_erase_of_mem hi]; omega)⟩
      rw [lt_iff_le_not_ge,lowLe,lowLe]
      exact ⟨Finset.erase_subset _ _,fun le => Finset.notMem_erase i F (le hi)⟩

open Classical in
theorem upperRank (n : ℕ) {J : Ideal T} (a : reaches J n) :
    n ≤ (J.comap E.C).height.toNat + (if E.X ∈ J then 1 else 0) := by
  classical
  induction n generalizing J with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨hj,I,lt,h⟩ := a
    have hp := isOrd h
    have := ordinary_comap E I hp
    have := ordinary_comap E J hj
    have fi : (I.comap E.C).height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
    have fj : (J.comap E.C).height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
    have hn := ih h
    by_cases same : E.X ∈ I ↔ E.X ∈ J
    · have ht := Ideal.height_strict_mono_of_isPrime_of_isPrime (contraction_strict E I J hp hj lt same)
      have hlt : (I.comap E.C).height.toNat < (J.comap E.C).height.toNat := by
        apply (Nat.cast_lt (α := ENat)).mp
        rwa [ENat.natCast_toNat fi, ENat.natCast_toNat fj]
      rw [if_congr same rfl rfl] at hn
      omega
    · have xu : E.X ∉ I := fun hx => same ⟨fun _ => lt.le hx, fun _ => hx⟩
      have xv : E.X ∈ J := by
        by_contra hx
        exact same ⟨fun h => lt.le h,fun h => (hx h).elim⟩
      have lc : I.comap E.C ≤ J.comap E.C := Ideal.comap_mono lt.le
      have hn' := ENat.toNat_le_toNat (Ideal.height_mono lc) fj
      rw [ite_eq_right xu] at hn
      rw [ite_eq_left xv]
      omega

theorem highHt (n : ℕ) (p : Ideal (H K)) (hp : p.IsPrime) :
    reaches (high E p) n ↔ n ≤ p.height.toNat + 1 := by
  classical
  constructor
  · intro h
    have eq : (high E p).comap E.C = p := by
      ext a
      change E.coeff 0 (E.term 0 a) ∈ p ↔ _
      rw [E.same]
    simpa only [eq,ite_eq_left (xhi E p)] using upperRank E n h
  · induction n generalizing p with
    | zero => exact fun _ => hiOrd E p hp
    | succ n ih =>
      intro hn
      refine ⟨hiOrd E p hp,?_⟩
      by_cases h : n = 0
      · subst n
        have v : Valid ∅ := ⟨0,by simp⟩
        refine ⟨low E v,lt_of_le_not_ge ((crossLe E p v).mpr ?_) (noCross E p v),loOrd E v⟩
        rw [minimalF]; simp
      have ex : ¬ p.height ≤ ((n-1 : ℕ) : ENat) := by
        intro le
        have a := ENat.toNat_le_toNat le (by simp)
        rw [ENat.toNat_natCast] at a
        omega
      rw [Ideal.height_le_iff] at ex
      push Not at ex
      obtain ⟨q,hq,lt,ge⟩ := ex
      have fq : q.height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
      have z := ENat.toNat_le_toNat ge fq
      rw [ENat.toNat_natCast] at z
      refine ⟨high E q,?_,ih q hq (by omega)⟩
      rwa [lt_iff_le_not_ge,highLe,highLe,← lt_iff_le_not_ge]
theorem heightC {F : Finset Idx} (h : Valid F) (n : ℕ) :
    reaches (pull E S (low E h)) n ↔ n ≤ F.card :=
  (transport E S _ (loOrd E h) n).trans (lowHt E n h)
theorem heightD (hp : p.IsPrime) (n : ℕ) :
    reaches (pull E S (high E p)) n ↔ n ≤ p.height.toNat + 1 :=
  (transport E S _ (hiOrd E p hp) n).trans (highHt E n p hp)


end RingResearch.Height.Nagata
end
end

/- Idealizer -/
section
namespace RingResearch.Height.Poly
variable {H T k : Type} [CommRing H] [Ring T] [Field k] [Algebra k H]
    {σ : RingAut H} (E : Poly σ T) (S : Separates k σ)
theorem reduceW (x : T) : ∃ a : H, ∃ t : T, E.C a + E.w * t = x := by
  induction x using E.induction with
  | hz => exact ⟨0,0,by simp⟩
  | ha x y hx hy =>
    obtain ⟨a,s,rfl⟩ := hx
    obtain ⟨b,t,rfl⟩ := hy
    exact ⟨a+b,s+t,by rw [map_add,mul_add,add_add_add_comm]⟩
  | ht i b =>
    induction i generalizing b with
    | zero => exact ⟨b,0,by rw [mul_zero,add_zero]; rfl⟩
    | succ i ih =>
      obtain ⟨c,rfl⟩ := σ.surjective b
      obtain ⟨a,t,he⟩ := ih c
      refine ⟨a,t+E.term i c,?_⟩
      rw [mul_add,← add_assoc,he,Poly.w,sub_mul,one_mul,E.X_term,add_sub_cancel]

variable [IsDomain H]
theorem fixedField {b : H} (hb : σ b = b) (S : Separates k σ) : ∃ c : k, b = algebraMap k H c := by
  obtain ⟨t,ht,c,hc⟩ := S.split ⊥ (by simp) (by simp) b (by simp [hb])
  rw [Ideal.mem_bot] at ht hc
  exact ⟨c,sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left ht)⟩

/-- Membership in the idealizer of wT, tested on all elements of wT. -/
theorem idealizer (x : T) : x ∈ E.small S ↔ ∀ a : T, ∃ t, x * (E.w*a) = E.w*t := by
  constructor
  · rintro ⟨c,s,rfl⟩ a
    refine ⟨E.scalar k c * a + s * (E.w*a),?_⟩
    rw [add_mul,mul_add E.w,← mul_assoc E.w (E.scalar k c),E.w_comm S,mul_assoc,mul_assoc]
  · intro ideal
    obtain ⟨z,hz⟩ := ideal 1
    rw [mul_one] at hz
    obtain ⟨a,t,rfl⟩ := E.reduceW x
    obtain ⟨b,rfl⟩ := σ.surjective a
    have eq : E.w * (z-t*E.w-E.C b) = E.C (b-σ b) := by
      rw [mul_sub,mul_sub,← hz,add_mul,mul_assoc E.w,add_sub_cancel_right,
        Poly.w,mul_sub,sub_mul,one_mul,mul_one,E.XC,sub_sub_sub_cancel_left,map_sub]
    have hb := E.w_constant _ eq
    rw [hb,mul_zero,← map_zero E.C] at eq
    obtain ⟨c,hc⟩ := fixedField (sub_eq_zero.mp (E.C_inj eq.symm)).symm S
    exact ⟨c,t,by rw [hc,S.fixed]; rfl⟩

omit [IsDomain H] in
include S in
theorem scalarCentral (c : k) (x : T) : E.scalar k c * x = x * E.scalar k c := by
  induction x using E.induction with
  | hz => simp
  | ha a b ha hb => rw [mul_add,add_mul,ha,hb]
  | ht i b =>
    have hx : Commute (E.scalar k c) E.X := (show E.X * E.scalar k c = E.scalar k c * E.X by
      change E.X * E.C _ = E.C _ * E.X
      rw [E.XC,S.fixed]).symm
    have hb : Commute (E.scalar k c) (E.C b) := by
      change E.C (algebraMap k H c) * E.C b = E.C b * E.C (algebraMap k H c)
      rw [← map_mul,← map_mul,mul_comm]
    rw [E.term_eq]
    exact (hb.mul_right (hx.pow_right i)).eq

@[instance_reducible] def smallAlgebra : Algebra k (E.small S) :=
  ((E.scalar k).codRestrict (E.small S) (E.scalar_mem S)).toAlgebra'
    (fun c x => Subtype.ext (E.scalarCentral S c x.val))


end RingResearch.Height.Poly
open RingResearch.Height.Nagata
theorem RingResearch.Height.Nagata.fieldZero : CharZero K where
  cast_injective := by
    intro a b e
    apply Nat.cast_injective (R := ℚ)
    let φ := embed.comp (MvPolynomial.C : ℚ →+* B ℚ)
    apply φ.injective
    rwa [map_natCast,map_natCast]
end

/- Third -/
section
namespace RingResearch
open Height Height.Nagata _root_.RingResearch.Infinite MulOpposite Order
variable {A : Type} [Ring A]

theorem chainLower (n : ℕ) (f : Fin (n+1) → Ideal A) (hf : StrictMono f)
    (hp : ∀ i, (f i).IsPrime) : ¬ Below n (Over (f 0)) := by
  induction n with
  | zero =>
    rintro (hs|⟨a,ha,_⟩)
    · exact (hp 0).1 (congrArg Subtype.val (hs.elim ⟨f 0,le_rfl⟩ ⟨⊤,le_top⟩))
    · rw [Nat.cast_zero] at ha
      exact not_lt_zero ha
  | succ n ih =>
    rw [Nat.cast_succ,← succ_eq_add_one,below_succ_iff]
    intro h
    apply ih (fun i => f i.succ) (fun _ _ e => hf (Fin.succ_lt_succ_iff.mpr e))
      (fun i => hp _)
    exact Over.drop (hf (Fin.succ_pos _)) (hp 0) h

theorem chainNoBound (n : ℕ) (f : Fin (n+2) → Ideal A) (hf : StrictMono f)
    (hp : ∀ i, (f i).IsPrime) : ¬ KrullLE A n A := by
  intro h
  exact chainLower (n+1) f hf hp (.inr ⟨n,Nat.cast_lt.mpr n.lt_succ_self,
    (krullLE_iff.mp h).pull (OrderEmbedding.subtype _)⟩)

theorem tallModules {P : Ideal A} (h : Tall P) :
    ∀ a : Ord, a < Ordinal.omega0 → ¬ KrullLE A a A ∧ ¬ KrullLE Aᵐᵒᵖ a Aᵐᵒᵖ := by
  intro a ha
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp ha
  obtain ⟨f,hf,_,hp⟩ := h (n+1)
  let F (i) := @fromLeft A _ (f i) (hp i).1
  refine ⟨chainNoBound n f hf (fun i => (hp i).2.1),
    chainNoBound n F ?_ (fun i => @prime_op A _ _ (hp i).1 (hp i).2.1)⟩
  intro i j lt
  exact lt_of_le_not_ge (fun _ hx => (hf lt).le hx)
    (fun e => (hf lt).not_ge (fun x hx => e (show op x ∈ F j from hx)))

set_option maxHeartbeats 800000 in
theorem paperThree :
    ∃ (k : Type) (_ : Field k) (_ : CharZero k) (R : Type) (_ : Ring R) (_ : Algebra k R),
    IsDomain R ∧ IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ ∧
    ∃ (P : Ideal R) (φ : R →ₐ[k] k), Function.Surjective φ ∧ RingHom.ker φ = P ∧
      Ordinary P ∧ P.IsMaximal ∧ Tall P ∧ ¬ FiniteHeight P ∧
      (∀ Q : Ideal R, Ordinary Q → Q ≠ P → FiniteHeight Q) ∧
      (∀ Q : Ideal R, Ordinary Q → Q.IsPrime) ∧ PrimeDCC R ∧
      (∀ Q : Ideal R, Ordinary Q → Q ≠ ⊥ → ∃ I ≤ Q, HeightOne I) ∧
      ∀ a : Ord, a < Ordinal.omega0 → ¬ KrullLE R a R ∧ ¬ KrullLE Rᵐᵒᵖ a Rᵐᵒᵖ := by
  let _ := natAction (σ u u_ne)
  let E := standard (σ u u_ne)
  let D := diagonal u u_ne w_inj w_ne
  let S := D.sep
  have := E.domain
  let _ := E.smallAlgebra S
  let φ : E.small S →ₐ[K] K :=
    { E.aug S with
      commutes' := by
        intro c
        obtain ⟨s,hs⟩ := E.rep S (algebraMap K (E.small S) c)
        change E.aug S (algebraMap K (E.small S) c) = c
        exact E.scalar_unique (s := s) (t := 0) (hs.trans (by rw [mul_zero,add_zero]; rfl)) }
  have ht := E.tall S (blocks u u_ne)
  have hb := E.ordinary_bound S (E.height_bound (ordinary_comap E) (contraction_strict E))
  have hd := dcc_except_one (RingHom.ker (E.aug S)) hb
  exact ⟨K,inferInstance,fieldZero,E.small S,inferInstance,E.smallAlgebra S,inferInstance,
    E.left_noeth S,E.right_noeth S D.inverse.sep,RingHom.ker (E.aug S),φ,E.aug_surj S,rfl,
    ordinary_of_complete inferInstance (RingHom.ker_isPrime _),
    RingHom.ker_isMaximal_of_surjective _ (E.aug_surj S),ht,tall_infinite ht,hb,
    E.ordinary_complete S (Nagata.ordinary_complete E),hd,height_one_below hd,tallModules ht⟩

end RingResearch
end
open RingResearch
open RingResearch.Height.Nagata
#print axioms all_pairs
#print axioms paperOne
#print axioms Frame.factorDCC
#print axioms maxOfDcc
#print axioms paperTwo
#print axioms RingResearch.Infinite.quotientQ
#print axioms RingResearch.Infinite.properBoth
#print axioms RingResearch.Infinite.rationalAlgebra
#print axioms RingResearch.Infinite.Extension.restriction
#print axioms specIso
#print axioms classifyR
#print axioms contractGood
#print axioms lowLe
#print axioms highLe
#print axioms crossLe
#print axioms noCross
#print axioms pullLe
#print axioms below
#print axioms incomparable
#print axioms minimalF
#print axioms heightC
#print axioms heightD
#print axioms Height.Poly.idealizer
#print axioms fieldZero
#print axioms tallModules
#print axioms paperThree

