module

public import RingResearch.ACRows

@[expose] public section


/-!
# The first kernel, before the infinite descent

The shifted copy of B occurs on the opposite side. The argument only
needs B T ⊆ T E in the chosen orientation.
-/

namespace RingResearch.Infinite

variable {A F : Type} [Ring A] [Field F] {u : F →+* A} {K L : Subfield F}
  {B E : Subring A} {T : A} {V : AddSubgroup A}

def Horizontal (B E : Subring A) (T : A) :=
  ∀ V : AddSubgroup A, ClosedR E V → T ∈ V → ∀ z ∈ E, z*T ∈ V → ∃ b ∈ B, z-b ∈ V

theorem Horizontal.neg (h : Horizontal B E T) : Horizontal B E (-T) := by
  intro V cv ht z hz he
  rw [mul_neg] at he
  exact h _ cv (V.neg_mem_iff.mp ht) _ hz (V.neg_mem_iff.mp he)

namespace Normal
variable (r : Normal u L T B E)
include r

theorem ring : rows u L T B ≤ E.toAddSubgroup := rows.ring_le (fun _ h => r.sub h) r.vert r.field

theorem constant (cv : ClosedR E V) (bt : ∀ b ∈ B, b*T ∈ V)
    {z} (hz : z ∈ E) : ∃ w ∈ spanR (scalar u L) B, z-w ∈ V := by
  have h : z ∈ spanR (scalar u L) B ⊔ V := by
    refine rows.le ?_ (r.full hz)
    intro b hb e f hf
    cases e with
    | zero =>
      rw [pow_zero,mul_one]
      exact (show spanR (scalar u L) B ≤ spanR (scalar u L) B ⊔ V from le_sup_left)
        (spanR.mul hb (scalar.mk hf))
    | succ e =>
      rw [pow_succ',← mul_assoc]
      exact (show V ≤ spanR (scalar u L) B ⊔ V from le_sup_right)
        (cv (cv (bt b hb) (E.pow_mem r.vert e)) (r.field (scalar.mk hf)))
  obtain ⟨w,hw,v,hv,rfl⟩ := AddSubgroup.mem_sup.mp h
  exact ⟨w,hw,by rw [add_sub_cancel_left]; exact hv⟩

theorem first_derive (cv : ClosedR E V) (bt : ∀ b ∈ B, b*T ∈ V)
    (D : F → F) (d : ∀ f ∈ L, br (u f) T = u (D f)) :
    Derived u L B (fun _ => D) (fun z => z*T ∈ V) V := by
  intro s p f hp hf e n
  have h : (∑ i ∈ s, p i*T*u (f i)) ∈ V :=
    sum_mem fun i hi => cv (bt _ (hp _ hi)) (r.field (scalar.mk (hf _ hi)))
  have eq : vec u s p (fun i => D (f i)) = (∑ i ∈ s, p i*T*u (f i)) - vec u s p f*T := by
    simp only [vec,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← d _ (hf i hi),br_eq,mul_sub,← mul_assoc,← mul_assoc]
  rw [eq]
  exact V.sub_mem h e

theorem first (kb : scalar u K ≤ B) (normal : ∀ b ∈ B, b*T ∈ principal T E)
    (D : F → F) (d : ∀ f ∈ L, br (u f) T = u (D f))
    (con : Constants K L (fun _ => D)) : Horizontal B E T := by
  intro V cv tv z hz e
  have bt (b) (hb : b ∈ B) : b*T ∈ V := cv.princ tv (normal _ hb)
  obtain ⟨w,hw,h⟩ := r.constant cv bt hz
  have ew : w*T ∈ V := by
    have hh := cv h r.vert
    rw [sub_mul] at hh
    simpa using V.sub_mem e hh
  obtain ⟨a,ha,he⟩ := con.reduce (cv.smaller r.field) T (fun _ hv => cv hv r.vert)
    (r.first_derive cv bt D d) hw ew
  have ab : spanR (scalar u K) B ≤ B.toAddSubgroup :=
    spanR.le' ((closed_self B).smaller kb) (fun _ h => h)
  exact ⟨a,ab ha,by simpa using V.add_mem h he⟩

end Normal
end RingResearch.Infinite
