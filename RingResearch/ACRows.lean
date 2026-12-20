module

public import RingResearch.ACEliminate

@[expose] public section


/-!
# Normal forms for a single extension

Rows are finite sums of b T^e u(f), with b on the old side and f on
the coefficient side. All multiplication takes place in the ambient ring.
-/

namespace RingResearch.Infinite

variable {A F : Type} [Ring A] [Field F] {u : F →+* A} {K L : Subfield F}
  {U : Set A} {B E : Subring A} {T : A}

def atoms (T : A) (U : Set A) : Set A := {w | ∃ b ∈ U, ∃ e : ℕ, b*T^e = w}

def rows (u : F →+* A) (L : Subfield F) (T : A) (U : Set A) :=
  spanR (scalar u L) (atoms T U)

namespace rows

theorem term {b f} (hb : b ∈ U) (e : ℕ) (hf : f ∈ L) :
    b*T^e*u f ∈ rows u L T U := spanR.mul (show b*T^e ∈ atoms T U from
      ⟨_,hb,e,rfl⟩) (scalar.mk hf)

theorem power {b} (hb : b ∈ U) (e : ℕ) : b*T^e ∈ rows u L T U :=
  spanR.base (show b*T^e ∈ atoms T U from ⟨_,hb,e,rfl⟩)

theorem base {b} (hb : b ∈ U) : b ∈ rows u L T U := by
  simpa using power (u := u) (L := L) (T := T) hb 0

theorem le {V : AddSubgroup A}
    (h : ∀ b ∈ U, ∀ (e : ℕ), ∀ f ∈ L, b*T^e*u f ∈ V) : rows u L T U ≤ V := by
  apply spanR.le
  rintro _ ⟨b,hb,e,rfl⟩ t ht
  obtain ⟨f,hf,rfl⟩ := scalar_in.mp ht
  exact h _ hb _ _ hf

theorem ind {Q : A → Prop} (z : Q 0)
    (add : ∀ b ∈ U, ∀ (e : ℕ), ∀ f ∈ L, ∀ y, Q y → Q (b*T^e*u f+y))
    {a} (ha : a ∈ rows u L T U) : Q a := by
  refine spanR.ind z ?_ ha
  rintro _ ⟨b,hb,e,rfl⟩ t ht
  obtain ⟨f,hf,rfl⟩ := scalar_in.mp ht
  exact add b hb e f hf

theorem mono (kl : K ≤ L) : rows u K T U ≤ rows u L T U :=
  le fun _ hb e _ hf => term hb e (kl hf)

theorem ring_le (bu : ∀ a ∈ U, a ∈ E) (ht : T ∈ E) (hl : scalar u L ≤ E) :
    rows u L T U ≤ E.toAddSubgroup :=
  le fun _ hb e _ hf => E.mul_mem (E.mul_mem (bu _ hb) (E.pow_mem ht e)) (hl (scalar.mk hf))

theorem closed : ClosedR (scalar u L) (rows u L T U) := spanR.closed _ _

theorem actT (d : ∀ f ∈ L, br (u f) T ∈ scalar u L) :
    T ∈ action (rows u L T U) := by
  let V := rows u L T U
  suffices h : V ≤ V.comap (AddMonoidHom.mulRight T) from fun _ hz => h hz
  apply le
  intro b hb e f hf
  change b*T^e*u f*T ∈ V
  have h₁ : b*T^(e+1)*u f ∈ V := term hb (e+1) hf
  have h₂ : b*T^e*br (u f) T ∈ V := closed (power hb e) (d f hf)
  have eq : b*T^e*u f*T = b*T^(e+1)*u f - b*T^e*br (u f) T := by
    rw [pow_succ,br_eq,mul_sub]; noncomm_ring
  rw [eq]
  exact V.sub_mem h₁ h₂

theorem actB {Z : A} (hz : Z ∈ B) (ht : T ∈ action (rows u L T B))
    (zt : br Z T ∈ action (rows u L T B))
    (zl : ∀ f ∈ L, br Z (u f) ∈ action (rows u L T B)) : Z ∈ action (rows u L T B) := by
  let V := rows u L T B
  suffices h : V ≤ V.comap (AddMonoidHom.mulRight Z) from fun _ hw => h hw
  apply le
  intro b hb e f hf
  change b*T^e*u f*Z ∈ V
  have hT : T ∈ stable (action V) Z := ⟨ht,zt⟩
  have hL : u f ∈ stable (action V) Z :=
    ⟨action_le.mpr closed (scalar.mk hf),zl _ hf⟩
  have k := (stable (action V) Z).mul_mem ((stable (action V) Z).pow_mem hT e) hL
  have v₁ : b*br Z (T^e*u f) ∈ V := k.2 b (base hb)
  have v₂ : b*Z*T^e*u f ∈ V := term (B.mul_mem hb hz) e hf
  have e' : b*T^e*u f*Z = b*br Z (T^e*u f)+b*Z*T^e*u f := by
    rw [br_eq]; noncomm_ring
  rw [e']
  exact V.add_mem v₁ v₂

theorem full (h : E ≤ action (rows u L T B)) : E.toAddSubgroup ≤ rows u L T B := by
  intro a ha
  simpa using h ha _ (base B.one_mem)

end rows

structure Normal (u : F →+* A) (L : Subfield F) (T : A) (B E : Subring A) : Prop where
  sub : B ≤ E
  field : scalar u L ≤ E
  vert : T ∈ E
  full : E.toAddSubgroup ≤ rows u L T B

end RingResearch.Infinite
