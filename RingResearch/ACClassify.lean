module

public import RingResearch.ACPeel

@[expose] public section


/-!
# Classification in terms of the field-of-definition bound
-/

namespace RingResearch.Infinite
variable {A F : Type} [Ring A] [Field F] {u : F →+* A} {K L : Subfield F}
  {B E : Subring A} {T Z Y : A} {c : F} {r : Chart u K L T B E} {j : Jets K L}
  {V : AddSubgroup A}

theorem signs {n : ℕ} {x : A} (h : (-1:A)^n * x ∈ V) : x ∈ V := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',mul_assoc,neg_one_mul] at h
    exact ih (V.neg_mem_iff.mp h)

namespace Motion
variable [Nontrivial A] [CharZero F] (m : Motion r j Z c) (a : Track r j)
include m a

theorem leading (s : Shifted u j Z Y c) (cv : ClosedR E V)
    (defn : Defined u L K T B E V) {b z n} (hb : b ∈ B)
    (hz : z-b*T^n ∈ block u K T B n) (he : z ∈ E) (hv : z*Y ∈ V)
    (pos : z ∈ V ∨ Y = Z + u c * u (j.g 0)) : b ∈ V := by
  by_cases h : n = 0 ∧ z ∈ V
  · obtain ⟨rfl,hz'⟩ := h
    have hh := block.zero hz
    rw [pow_zero,mul_one,sub_eq_zero] at hh
    exact hh ▸ hz'
  have ax : n = 0 → Y = Z + u c * u (j.g 0) :=
    fun en => pos.resolve_left fun vz => h ⟨en,vz⟩
  have rd := (m.low_sum a s hz).add' (m.high_atom a s hb ax)
  rw [← add_mul,sub_add_cancel] at rd
  have hd := defn.scanTo (cv.smaller r.field) j.kl (j.jlin n) (j.jmem n)
    (E.mul_mem he (m.inside s)) hv
  exact m.cancel cv (signs (rd.mem (r.scan_fun (j.jlin n)) hd))

theorem peel (s : Shifted u j Z Y c) (cv : ClosedR E V)
    (defn : Defined u L K T B E V) {z} (hz : z ∈ rows u K T B)
    (hv : z*Y ∈ V) (pos : z ∈ V ∨ Y = Z + u c * u (j.g 0)) :
    z ∈ rows u L T {b | b ∈ B ∧ b ∈ V} := by
  let W := rows u L T {b | b ∈ B ∧ b ∈ V}
  obtain ⟨n,hn⟩ := block.exists_bound hz
  clear hz
  induction n generalizing z with
  | zero => rw [block.zero hn]; exact W.zero_mem
  | succ n ih =>
    obtain ⟨b,hb,he⟩ := r.pure_top hn
    have bv := m.leading a s cv defn hb he
      (r.toNormal.ring (rows.mono j.kl (block.rows_le _ hn))) hv pos
    have v := cv bv (E.pow_mem r.vert n)
    have h : (z-b*T^n)*Y ∈ V := by
      rw [sub_mul]; exact V.sub_mem hv (cv v (m.inside s))
    have p := pos.imp_left fun vz => V.sub_mem vz v
    have t : b*T^n ∈ W := rows.power (show b ∈ {b | b ∈ B ∧ b ∈ V} from ⟨hb,bv⟩) n
    simpa using W.add_mem (ih h p he) t

theorem split (cv : ClosedR E V) (defn : Defined u L K T B E V) :
    SplitOver u L T B E V :=
  defn.split (fun _ hz hv => m.peel a (Or.inl rfl : Shifted u j Z Z c) cv defn hz
    (cv hv (r.sub m.old)) (Or.inl hv))

theorem inject (hy : Y = Z + u c * u (j.g 0)) (cv : ClosedR E V)
    (defn : Defined u L K T B E V) {z} (hz : z ∈ E) (hv : z*Y ∈ V) : z ∈ V := by
  have s : Shifted u j Z Y c := Or.inr hy
  obtain ⟨w,hw,eh⟩ := m.reduced a s cv defn hz hv
  have vw : w*Y ∈ V := by
    have h := cv eh (m.inside s)
    rw [sub_mul] at h
    simpa using V.sub_mem hv h
  have le : rows u L T {b | b ∈ B ∧ b ∈ V} ≤ V := rows.le fun _ hb e _ hf =>
    cv (cv hb.2 (E.pow_mem r.vert e)) (r.field (scalar.mk hf))
  simpa using V.add_mem eh (le (m.peel a s cv defn hw vw (Or.inr hy)))

end Motion

theorem Classification.neg {i : ℕ} {Y : ℕ → A} {q}
    (h : Classification B E T i Y q) : Classification B E (-T) i Y q := by
  refine ⟨?_,h.inject,h.reflect⟩
  intro V cv qv b hb y hy he
  have e : b+(-y)*T ∈ V := by rw [neg_mul]; rwa [mul_neg] at he
  exact V.neg_mem_iff.mp (h.separate V cv qv b hb _ (E.neg_mem hy) e)

theorem Track.classify [Nontrivial A] [CharZero F] (a : Track r j)
    {i : ℕ} {Y : ℕ → A} {q : A} (m : Motion r j Z c)
    (all : ∀ k < i, ∃ z d, Motion r j z d ∧ Y k = z + u d * u (j.g 0))
    (bounded : ∀ V : AddSubgroup A, ClosedR E V → q ∈ V → ∃ n, Defined u L (j.S n) T B E V) :
    Classification B E T i Y q := by
  have key {V : AddSubgroup A} (cv : ClosedR E V) (hq : q ∈ V) : Defined u L K T B E V := by
    obtain ⟨n,hn⟩ := bounded V cv hq
    exact m.descend a cv hn
  exact ⟨fun _ cv hq _ hb _ hy hv => r.separate a.stay cv (m.split a cv (key cv hq)) hb hy hv,
    fun _ cv hq k hk _ hy hv => by
      obtain ⟨_,_,mo,e⟩ := all k hk
      exact mo.inject a e cv (key cv hq) hy hv,
    fun _ _ cv cw hq _ => (m.split a cv (key cv hq)).reflect r.toNormal cw⟩

end RingResearch.Infinite
