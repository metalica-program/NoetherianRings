module

public import RingResearch.ACVertical

@[expose] public section


/-!
# Finite coefficient vectors with no independence requirement
-/

namespace RingResearch.Infinite
variable {A F : Type} [Ring A] [Field F]
  {u : F →+* A} {K L : Subfield F} {P : Set A}

theorem spanR.ind {T : Subring A} {p : A → Prop} (z : p 0)
    (add : ∀ a ∈ P, ∀ t ∈ T, ∀ y, p y → p (a*t+y)) {b} (hb : b ∈ spanR T P) : p b := by
  induction hb using AddSubgroup.closure_induction_left with
  | zero => exact z
  | add_left x hx y _ ih =>
    obtain ⟨a,ha,t,ht,rfl⟩ := hx
    exact add _ ha _ ht y ih
  | neg_add_cancel x hx y _ ih =>
    obtain ⟨a,ha,t,ht,rfl⟩ := hx
    rw [← mul_neg]
    exact add _ ha _ (T.neg_mem ht) _ ih

def vec (u : F →+* A) (s : Finset ℕ) (p : ℕ → A) (f : ℕ → F) : A :=
  ∑ i ∈ s, p i * u (f i)

variable {s : Finset ℕ} {p : ℕ → A} {f g : ℕ → F}

theorem vec.present {z} (hz : z ∈ spanR (scalar u L) P) :
    ∃ (s : Finset ℕ) (p : ℕ → A) (f : ℕ → F), (∀ i ∈ s, p i ∈ P) ∧
      (∀ i ∈ s, f i ∈ L) ∧ vec u s p f = z := by
  let Q (v : A) := ∃ (s : Finset ℕ) (p : ℕ → A) (f : ℕ → F), (∀ i ∈ s, p i ∈ P) ∧
      (∀ i ∈ s, f i ∈ L) ∧ vec u s p f = v
  refine spanR.ind (p := Q) ⟨∅,0,0,by simp,by simp,by simp [vec]⟩ ?_ hz
  rintro a ha t ht y ⟨s,p,f,hp,hf,rfl⟩
  obtain ⟨b,hb,rfl⟩ := scalar_in.mp ht
  obtain ⟨j,hj⟩ := s.exists_notMem
  refine ⟨insert j s,Function.update p j a,Function.update f j b,?_,?_,?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h
    · simpa using ha
    · rw [Function.update_of_ne (show i ≠ j from fun e => hj (e ▸ h))]
      exact hp i h
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h
    · simpa using hb
    · rw [Function.update_of_ne (show i ≠ j from fun e => hj (e ▸ h))]
      exact hf i h
  · rw [vec,Finset.sum_insert hj,Function.update_self,Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have e : i ≠ j := fun e => hj (e ▸ hi)
    rw [Function.update_of_ne e,Function.update_of_ne e]

theorem vec.mem (hp : ∀ i ∈ s, p i ∈ P) (hf : ∀ i ∈ s, f i ∈ L) :
    vec u s p f ∈ spanR (scalar u L) P :=
  sum_mem (fun i hi => spanR.mul (hp i hi) (scalar.mk (hf i hi)))

theorem vec.scale (u : F →+* A) (s p f) (c : F) :
    vec u s p (fun i => f i * c) = vec u s p f * u c := by
  simp only [vec,Finset.sum_mul,map_mul,mul_assoc]

theorem vec.sub (u : F →+* A) (s p f g) :
    vec u s p (fun i => f i - g i) = vec u s p f - vec u s p g := by
  simp only [vec,map_sub,mul_sub,Finset.sum_sub_distrib]

theorem vec.remove (u : F →+* A) (p : ℕ → A) {j} (hj : j ∈ s) (e : f j = 0) :
    vec u s p f = vec u (s.erase j) p f := by
  have h := Finset.sum_erase_add s (fun i => p i*u (f i)) hj
  rw [e,map_zero,mul_zero,add_zero] at h
  exact h.symm

theorem vec.clear (u : F →+* A) (p : ℕ → A) (f : ℕ → F) {j}
    (hj : j ∈ s) (e : g j ≠ 0) :
    vec u (s.erase j) p (fun i => f i - g i * (f j / g j)) =
      vec u s p f - vec u s p g * u (f j / g j) := by
  have eq : (fun i => f i - g i * (f j / g j)) j = 0 := by
    dsimp only
    rw [mul_div_cancel₀ _ e,sub_self]
  rw [← vec.remove u p hj eq,vec.sub,vec.scale]

end RingResearch.Infinite
