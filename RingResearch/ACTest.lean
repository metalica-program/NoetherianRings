module

public import RingResearch.ACLeibniz

@[expose] public section


/-!
# A triangular test for a direction to detect every old operator
-/

namespace RingResearch.Infinite

variable {A F : Type} [Ring A] [Field F] {u : F →+* A} {K L : Subfield F}
  {i m : ℕ} {h x y : F}

structure Test (K L : Subfield F) (m : ℕ) where
  D : ℕ → F →+ F
  v : ℕ → F
  kl : K ≤ L
  leib : ∀ j < m, Leib (D j)
  old : ∀ j < m, ∀ f ∈ K, D j f = 0
  vl : ∀ i < m, v i ∈ L
  affine : ∀ i < m, ∀ j < m, D j (v i) ∈ K
  diag : ∀ i < m, D i (v i) = 1
  upper : ∀ i < m, ∀ j < i, D j (v i) = 0

namespace Test
variable (t : Test K L m)

structure Color (i : ℕ) (x : F) : Prop where
  mem : x ∈ L
  nz : x ≠ 0
  early : ∀ j < i, t.D j x = 0
  poly : ∀ j < m, Short (t.D j) x

def Marked (u : F →+* A) (h : F) (i : ℕ) (a : A) :=
  ∃ n f, cut (u h) n a = u f ∧ t.Color i f

theorem color {x} (hx : x ∈ K) (nz : x ≠ 0) : t.Color m x :=
  ⟨t.kl hx,nz,fun j hj => t.old j hj x hx,fun j hj => Short.killed (t.old j hj x hx)⟩

variable {t}

theorem Color.down (c : t.Color (i+1) x) : t.Color i x :=
  ⟨c.mem,c.nz,fun j hj => c.early j (by omega),c.poly⟩

theorem Color.step [CharZero F] (c : t.Color i x) (hi : i < m) (n : ℕ) :
    t.Color i ((n+1) • (x*t.v i)) where
  mem := L.toSubring.toAddSubgroup.nsmul_mem (L.mul_mem c.mem (t.vl i hi)) _
  nz := by
    simpa only [zero_add] using (c.poly i hi).survive (t.leib i hi) (t.diag i hi) c.nz n
      (show t.D i 0 = 0 from map_zero _)
  early j hj := by
    rw [map_nsmul,t.leib j (hj.trans hi),c.early j hj,t.upper i hi j hj,
      mul_zero,zero_mul,add_zero,smul_zero]
  poly j hj := ((c.poly j hj).mul_affine (t.leib j hj)
    (t.old j hj _ (t.affine _ hi j hj))).smul _

theorem Color.mix [CharZero F] (a : t.Color (i+1) x) (b : t.Color i y)
    (hi : i < m) (n : ℕ) : t.Color i (x + (n+1) • (y*t.v i)) where
  mem := L.add_mem a.mem (b.step hi n).mem
  nz := (b.poly i hi).survive (t.leib i hi) (t.diag i hi) b.nz n (a.early i (Nat.lt_succ_self _))
  early j hj := by
    rw [map_add,a.down.early j hj,(b.step hi n).early j hj,add_zero]
  poly j hj := (a.poly j hj).add ((b.step hi n).poly j hj)

theorem Marked.protect [Nontrivial A] {a} (ma : t.Marked u h i a) : Protected u L h a := by
  obtain ⟨n,f,e,c⟩ := ma
  refine ⟨n,?_,?_⟩
  · rw [e]; exact scalar.mk c.mem
  · rw [e]; exact fun he => c.nz (u.injective (he.trans (map_zero u).symm))

theorem scalar_over {a : A} {n} (e : cut (u h) n a = u x) :
    cut (u h) (n+1) a = 0 := by rw [cut_succ,e,scalar.br]

theorem next {b X : A} {n} (e : cut (u h) n b = u x) (v : br (u h) X = u y) :
    cut (u h) (n+1) (b*X) = u ((n+1) • (x*y)) := by
  have hx : cut (u h) 1 X = u y := v
  rw [cut_top n 1 (scalar_over e) (scalar_over hx),Nat.choose_symm_add,
    Nat.choose_one_right,e,hx,map_nsmul,map_mul]

theorem combine [CharZero F] {a b X : A} (hi : i < m) (v : br (u h) X = u (t.v i))
    (ma : a ≠ 0 → t.Marked u h (i+1) a) (mb : b ≠ 0 → t.Marked u h i b)
    (nz : a+b*X ≠ 0) : t.Marked u h i (a+b*X) := by
  by_cases eb : b = 0
  · rw [eb,zero_mul,add_zero] at nz ⊢
    obtain ⟨n,f,e,c⟩ := ma nz
    exact ⟨_,_,e,c.down⟩
  obtain ⟨n,f,e,c⟩ := mb eb
  have prod := next e v
  by_cases ea : a = 0
  · rw [ea,zero_add]
    exact ⟨_,_,prod,c.step hi n⟩
  obtain ⟨k,g,eg,cg⟩ := ma ea
  rcases lt_trichotomy k (n+1) with lt|eq|gt
  · exact ⟨n+1,_,by rw [map_add,cut_after (scalar_over eg) lt,zero_add,prod],c.step hi n⟩
  · subst k
    exact ⟨n+1,_,by rw [map_add,eg,prod,map_add],cg.mix c hi n⟩
  · exact ⟨k,_,by rw [map_add,cut_after (scalar_over prod) gt,add_zero,eg],cg.down⟩

end Test
end RingResearch.Infinite
