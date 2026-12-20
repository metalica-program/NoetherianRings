module

public import RingResearch.ACSeparate

@[expose] public section


/-!
# Definition over a smaller coefficient field
-/

namespace RingResearch.Infinite
variable {A F : Type} [Ring A] [Field F] {u : F →+* A} {K M S L : Subfield F}
  {B E : Subring A} {T : A} {V : AddSubgroup A}

def lowSpan (u : F →+* A) (L S : Subfield F) (T : A) (B : Subring A)
    (V : AddSubgroup A) :=
  spanR (scalar u L) {w | w ∈ rows u S T B ∧ w ∈ V}

def Defined (u : F →+* A) (L S : Subfield F) (T : A) (B E : Subring A)
    (V : AddSubgroup A) := ∀ z ∈ E, z ∈ V → z ∈ lowSpan u L S T B V

theorem lowSpan.mono (le : M ≤ S) : lowSpan u L M T B V ≤ lowSpan u L S T B V :=
  spanR.mono fun _ h => ⟨rows.mono le h.1,h.2⟩

theorem lowSpan.closed : ClosedR (scalar u L) (lowSpan u L S T B V) := spanR.closed _ _

theorem lowSpan.base {z} (hz : z ∈ rows u S T B) (hv : z ∈ V) :
    z ∈ lowSpan u L S T B V := spanR.base (show z ∈ {w | w ∈ rows u S T B ∧ w ∈ V} from ⟨hz,hv⟩)

theorem lowSpan.le (cv : ClosedR (scalar u L) V) : lowSpan u L S T B V ≤ V :=
  spanR.le' cv (fun _ h => h.2)

theorem Defined.mono (a : Defined u L M T B E V) (le : M ≤ S) : Defined u L S T B E V :=
  fun _ he hv => lowSpan.mono le (a _ he hv)

theorem Defined.descend (a : Defined u L S T B E V) (cv : ClosedR (scalar u L) V)
    (sl : S ≤ L) {D : ℕ → F → F} (h : Constants M S D)
    (diff : Derived u S (atoms T B) D (· ∈ V) V) : Defined u L M T B E V := by
  have le : lowSpan u L S T B V ≤ lowSpan u L M T B V := by
    apply spanR.le' lowSpan.closed
    intro w hw
    exact h.descend (cv.smaller (scalar.le sl)) (lowSpan.closed.smaller (scalar.le sl))
      (fun _ hv hx => lowSpan.base hx hv) diff hw.1 hw.2
  exact fun _ he hv => le (a _ he hv)

theorem Defined.split (a : Defined u L K T B E V)
    (h : ∀ z ∈ rows u K T B, z ∈ V → z ∈ rows u L T {b | b ∈ B ∧ b ∈ V}) :
    SplitOver u L T B E V :=
  by
    intro z he hv
    refine spanR.le' rows.closed ?_ (a z he hv)
    exact fun w hw => h w hw.1 hw.2

def LinearOn (S L : Subfield F) (D : F →+ F) :=
  ∀ c ∈ S, ∀ f ∈ L, D (c*f) = c * D f

theorem LinearOn.smaller {D : F →+ F} (lin : LinearOn S L D) (ks : K ≤ S) :
    LinearOn K L D := fun c hc => lin c (ks hc)

theorem scan.scale {D : F →+ F} (lin : LinearOn S L D) (sl : S ≤ L)
    {z} (hz : z ∈ rows u S T B) {f} (hf : f ∈ L) :
    Sends (scan B u L T D) (z*u f) (z*u (D f)) := by
  refine rows.ind (Q := fun y => Sends (scan B u L T D) (y*u f) (y*u (D f)))
    (by rw [zero_mul,zero_mul]; exact Sends.zero _) ?_ hz
  intro b hb e c hc y ih
  rw [add_mul,add_mul]
  have h := scan.term (u := u) (T := T) hb D e (L.mul_mem (sl hc) hf)
  rw [lin _ hc _ hf,map_mul,map_mul,← mul_assoc,← mul_assoc] at h
  exact h.add ih

theorem Defined.scanTo (a : Defined u L S T B E V) (cv : ClosedR (scalar u L) V)
    (sl : S ≤ L) {D : F →+ F} (lin : LinearOn S L D) (st : ∀ f ∈ L, D f ∈ L)
    {z} (he : z ∈ E) (hv : z ∈ V) : z ∈ sendsTo (scan B u L T D) V := by
  refine spanR.le ?_ (a z he hv)
  intro b hb c hc
  obtain ⟨f,hf,rfl⟩ := scalar_in.mp hc
  exact ⟨_,cv hb.2 (scalar.mk (st f hf)),scan.scale lin sl hb.1 hf⟩

theorem Chart.pure_top (r : Chart u K L T B E) {n : ℕ}
    {z} (hz : z ∈ block u K T B (n+1)) :
    ∃ b ∈ B, z-b*T^n ∈ block u K T B n := by
  have d (f) (hf : f ∈ K) : br (u f) T ∈ scalar u K := by
    rw [br_zero.mpr (r.kt f hf).symm]; exact (scalar u K).zero_mem
  obtain ⟨b,hb,hz',_⟩ := block.leading d hz
  exact ⟨b,spanR.le' ((closed_self B).smaller r.frame.kb) (fun _ h => h) hb,hz'⟩

end RingResearch.Infinite
