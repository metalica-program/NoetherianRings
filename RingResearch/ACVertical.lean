module

public import RingResearch.ACScalar

@[expose] public section


/-!
# Coefficient functionals for the new operator
-/

namespace RingResearch.Infinite

variable {A F : Type} [Ring A] [Field F]
  {u : F →+* A} {K L : Subfield F} {E B : Subring A} {T : A} {H : ℕ → F →+ A}

def vertical (u : F →+* A) (L : Subfield F) (T : A) :
    ℕ → (ℕ → F →+ A) → A × A → Prop
  | 0, _, w => w = 0
  | n+1, H, w => ∃ f ∈ L, ∃ v, vertical u L T n (fun i => H (i+1)) v ∧
      w = (u f + T*v.1,H 0 f + v.2)

namespace vertical

variable {n m : ℕ} {z w : A × A}

theorem nil (n : ℕ) : vertical u L T n H 0 := by
  induction n generalizing H with
  | zero => rfl
  | succ n ih => exact ⟨0,L.zero_mem,0,ih,by simp [Prod.mk_zero_zero]⟩

theorem more (h : vertical u L T n H w) : vertical u L T (n+1) H w := by
  induction n generalizing H w with
  | zero => rw [show w = 0 from h]; exact nil _
  | succ n ih =>
    obtain ⟨f,hf,v,hv,rfl⟩ := h
    exact ⟨f,hf,v,ih hv,rfl⟩

theorem mono (le : n ≤ m) (h : vertical u L T n H w) : vertical u L T m H w := by
  induction le with
  | refl => exact h
  | step _ ih => exact more ih

theorem add (hz : vertical u L T n H z) (hw : vertical u L T n H w) :
    vertical u L T n H (z+w) := by
  induction n generalizing H z w with
  | zero => exact (congrArg₂ (· + ·) (show z = 0 from hz) (show w = 0 from hw)).trans (add_zero _)
  | succ n ih =>
    obtain ⟨f,hf,v,hv,rfl⟩ := hz
    obtain ⟨g,hg,r,hr,rfl⟩ := hw
    exact ⟨f+g,L.add_mem hf hg,v+r,ih hv hr,by
      simp only [Prod.mk_add_mk,map_add,Prod.fst_add,Prod.snd_add,mul_add]
      rw [add_add_add_comm (u f),add_add_add_comm (H 0 f)]⟩

theorem neg (hz : vertical u L T n H z) : vertical u L T n H (-z) := by
  induction n generalizing H z with
  | zero => exact (congrArg Neg.neg (show z = 0 from hz)).trans neg_zero
  | succ n ih =>
    obtain ⟨f,hf,v,hv,rfl⟩ := hz
    exact ⟨-f,L.neg_mem hf,-v,ih hv,by ext <;> simp [add_comm]⟩

theorem term (e : ℕ) {f} (hf : f ∈ L) : vertical u L T (e+1) H (T^e*u f,H e f) := by
  induction e generalizing H with
  | zero => exact ⟨f,hf,0,rfl,by simp⟩
  | succ e ih =>
    exact ⟨0,L.zero_mem,_,ih (H := fun i => H (i+1)),by simp [pow_succ',mul_assoc]⟩

theorem first (hl : scalar u L ≤ E) (ht : T ∈ E) (hz : vertical u L T n H z) :
    z.1 ∈ E := by
  induction n generalizing H z with
  | zero => rw [show z = 0 from hz]; exact E.zero_mem
  | succ n ih =>
    obtain ⟨f,hf,v,hv,rfl⟩ := hz
    exact E.add_mem (hl (scalar.mk hf)) (E.mul_mem ht (ih hv))

theorem left {c : F} (hc : c ∈ L) (ht : u c*T = T*u c)
    (h : ∀ i, ∀ f ∈ L, H i (c*f) = u c * H i f)
    (hz : vertical u L T n H z) : vertical u L T n H (multPair (u c) z) := by
  induction n generalizing H z with
  | zero => rw [show z = 0 from hz]; exact show multPair (u c) 0 = 0 by simp [multPair,Prod.mk_zero_zero]
  | succ n ih =>
    obtain ⟨f,hf,v,hv,rfl⟩ := hz
    refine ⟨c*f,L.mul_mem hc hf,_,ih (fun i => h (i+1)) hv,?_⟩
    simp only [multPair,mul_add,map_mul,h _ _ hf]
    rw [← mul_assoc (u c) T,ht,mul_assoc T]

def graph (u : F →+* A) (L : Subfield F) (T : A) (H : ℕ → F →+ A) :
    AddSubgroup (A × A) where
  carrier := {w | ∃ n, vertical u L T n H w}
  zero_mem' := ⟨0,rfl⟩
  add_mem' := by
    rintro x y ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨max i j,add (mono (le_max_left _ _) hi) (mono (le_max_right _ _) hj)⟩
  neg_mem' := by
    rintro x ⟨i,hi⟩
    exact ⟨i,neg hi⟩

theorem unique [Nontrivial A] {t : F} (hl : scalar u L ≤ E) (s : Slice E (u t) T) :
    Functional (graph u L T H) := by
  rintro z ⟨n,hz⟩ e
  induction n generalizing H z with
  | zero => rw [show z = 0 from hz]; rfl
  | succ n ih =>
    obtain ⟨f,hf,v,hv,rfl⟩ := hz
    obtain ⟨a,b⟩ := s.split_zero (scalar.br u t f) (first hl s.xin hv) e
    have ef := u.injective (a.trans (map_zero u).symm)
    change H 0 f+v.2 = 0
    rw [ef,map_zero,ih v hv b,add_zero]

end vertical

def coords (B : Subring A) (u : F →+* A) (L : Subfield F) (T : A) (H : ℕ → F →+ A) :=
  spread B (vertical.graph u L T H)

theorem coords.term {b f} (hb : b ∈ B) (e : ℕ) (hf : f ∈ L) :
    (b*T^e*u f,b*H e f) ∈ coords B u L T H := by
  rw [mul_assoc]
  exact spread.mul hb (show (T^e*u f,H e f) ∈ vertical.graph u L T H from ⟨_,vertical.term e hf⟩)

theorem coords.functional [Nontrivial A] [CharZero F] {t : F}
    (fr : Frame E (scalar u K) B) (kl : K ≤ L) (hl : scalar u L ≤ E)
    (s : Slice E (u t) T) (kt : ∀ c ∈ K, u c*T = T*u c)
    (h : ∀ i, ∀ c ∈ K, ∀ f ∈ L, H i (c*f) = u c * H i f) :
    Functional (coords B u L T H) := by
  apply fr.extend (scalar.rat u K) (vertical.unique hl s)
  · rintro _ ⟨n,hn⟩
    exact vertical.first hl s.xin hn
  · rintro a ha w ⟨n,hn⟩
    obtain ⟨c,hc,rfl⟩ := scalar_in.mp ha
    have hT : T ∈ central E (u c) := ⟨s.xin,br_zero.mpr (kt _ hc).symm⟩
    exact (vertical.first (E := central E (u c))
      (fun _ hf => ⟨hl hf,scalar.com (scalar.mk hc) hf⟩) hT hn).2
  · rintro a ha w ⟨n,hn⟩
    obtain ⟨c,hc,rfl⟩ := scalar_in.mp ha
    exact ⟨n,vertical.left (kl hc) (kt _ hc) (fun i => h i c hc) hn⟩

end RingResearch.Infinite
