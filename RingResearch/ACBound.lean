module

public import RingResearch.ACClassify

@[expose] public section


/-!
# A finite field of definition from the Noetherian slice quotient
-/

namespace RingResearch.Infinite
variable {A F : Type} [Ring A] [Field F] {u : F →+* A} {K L S : Subfield F}
  {B E : Subring A} {T x q : A} {r : Chart u K L T B E} {j : Jets K L}
  {V : AddSubgroup A}

def Guards (S : Subring A) (x : A) : Prop := ∀ y ∈ S, br x y ∈ S

theorem Guards.action (v : Guards (scalar u L) x)
    (cx : x ∈ action (rows u S T B)) (cv : ∀ a ∈ V, a*x ∈ V) :
    x ∈ action (lowSpan u L S T B V) := by
  let W := lowSpan u L S T B V
  suffices le : W ≤ W.comap (AddMonoidHom.mulRight x) from fun _ h => le h
  apply spanR.le
  intro a ha t ht
  change a*t*x ∈ W
  have hw : a ∈ W := lowSpan.base ha.1 ha.2
  have ax : a*x ∈ W := lowSpan.base (cx _ ha.1) (cv _ ha.2)
  have h := W.add_mem (lowSpan.closed hw (v _ ht)) (lowSpan.closed ax ht)
  rwa [br_eq,mul_sub,← mul_assoc,← mul_assoc,sub_add_cancel] at h

theorem Guards.of_field (h : ∀ f ∈ L, br (u f) x ∈ scalar u L) : Guards (scalar u L) x := by
  intro a ha
  obtain ⟨f,hf,rfl⟩ := scalar_in.mp ha
  rw [br_flip]; exact (scalar u L).neg_mem (h _ hf)

theorem Track.acts (a : Track r j) (cv : ClosedR E V) (n) :
    T ∈ action (lowSpan u L (j.S n) T B V) :=
  (Guards.of_field a.stay).action (rows.actT (a.low n)) (fun _ hz => cv hz r.vert)

theorem Track.tangent (a : Track r j) (cv : ClosedR E V) (n) {z} (hb : z ∈ B)
    (ht : br z T = 0) (gl : Guards (scalar u L) z) (gn : Guards (scalar u (j.S n)) z) :
    z ∈ action (lowSpan u L (j.S n) T B V) := by
  apply gl.action _ (fun _ hz => cv hz (r.sub hb))
  apply rows.actB hb (rows.actT (a.low n))
  · rw [ht]; exact (action _).zero_mem
  · exact fun _ hf => action_le.mpr rows.closed (gn _ (scalar.mk hf))

theorem Normal.contains (a : Normal u L T B E) (hq : q ∈ B)
    (cv : ClosedR E V) (hv : q ∈ V) (S : Subfield F) :
    principal q E ≤ lowSpan u L S T B V := by
  let W := lowSpan u L S T B V
  have he : rows u L T B ≤ W.comap (AddMonoidHom.mulLeft q) := by
    apply rows.le
    intro b hb e f hf
    change q*(b*T^e*u f) ∈ W
    rw [← mul_assoc,← mul_assoc]
    exact lowSpan.closed (lowSpan.base (rows.power (B.mul_mem hq hb) e)
      (cv (cv hv (a.sub hb)) (E.pow_mem a.vert e))) (scalar.mk hf)
  intro z hz
  obtain ⟨y,hy,rfl⟩ := in_principal.mp hz
  exact he (a.full hy)

theorem Chart.bounded (r : Chart u K L T B E) (j : Jets K L)
    (hq : q ∈ B) (cv : ClosedR E V) (hv : q ∈ V)
    {R : Subring A} (h : Noeth R (principal q E) E.toAddSubgroup)
    (st : ∀ n, R ≤ action (lowSpan u L (j.S n) T B V)) :
    ∃ n, Defined u L (j.S n) T B E V := by
  let G (n : ℕ) := lowSpan u L (j.S n) T B V
  have mg : Monotone G := fun _ _ e => lowSpan.mono (j.step e)
  have w (n) : InWindow R (principal q E) E.toAddSubgroup (G n) := by
    refine ⟨r.toNormal.contains hq cv hv _,?_,action_le.mp (st n)⟩
    apply spanR.le' ((closed_self E).smaller r.field)
    exact fun _ hz => r.toNormal.ring (rows.mono (j.sl n) hz.1)
  obtain ⟨n,hn⟩ := h _ mg w
  refine ⟨n,?_⟩
  intro z he hz
  obtain ⟨m,hm⟩ := j.bounded (r.full he)
  change z ∈ G n
  rw [hn _ (le_max_left n m)]
  exact mg (le_max_right _ _) (lowSpan.base hm hz)

end RingResearch.Infinite
