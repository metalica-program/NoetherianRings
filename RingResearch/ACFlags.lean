module

public import RingResearch.ACSplit

@[expose] public section


/-!
# Detection by ascending flags on the first stage
-/

namespace RingResearch.Infinite.Stair
open Height

variable {A : Type} [Ring A] (s : Stair A)

def series (n : ℕ) (V : AddSubgroup A) : ℕ → AddSubgroup A
  | 0 => V
  | k+1 => s.next (n+k) (series n V k)

theorem series_succ (n k) (V : AddSubgroup A) :
    s.series n V (k+1) = s.series (n+1) (s.next n V) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change s.next (n+(k+1)) (s.series n V (k+1)) = s.next (n+1+k) _
    rw [ih,show n+(k+1) = n+1+k by omega]

theorem series_mon (n k) {V W : AddSubgroup A} (h : V ≤ W) :
    s.series n V k ≤ s.series n W k := by
  induction k with
  | zero => exact h
  | succ k ih => exact s.next_mono _ ih

theorem series_cl {n} {V : AddSubgroup A} (h : ClosedR (s.S n) V) (k : ℕ) :
    ClosedR (s.S (n+k)) (s.series n V k) := by
  cases k with
  | zero => exact h
  | succ k => exact s.next_closed _ _

theorem series_p {n p w} {V : AddSubgroup A} (h : ClosedR (s.S n) V)
    (hp : p*w ∈ V) (k : ℕ) : p*s.walk n k w ∈ s.series n V k := by
  induction k with
  | zero => exact hp
  | succ k ih => exact s.next_p (s.series_cl h k) ih

theorem trace_cl {n k} {V : AddSubgroup A} (hv : ClosedR (s.D (n+k)) V) :
    ClosedR (s.D n) (V.comap (s.walk n k)) := by
  induction k generalizing V with
  | zero => exact hv
  | succ k ih =>
    apply ih (V := V.comap (s.push (n+k)))
    intro x hx y hy
    obtain ⟨c,hc,he⟩ := s.pushed _ x y hy
    change s.push (n+k) (x*y) ∈ V
    rw [he]
    exact hv hx hc

def flag (n : ℕ) (V : AddSubgroup A) (k : ℕ) :=
  (s.D n).toAddSubgroup ⊓ (s.series n V k).comap (s.walk n k)

theorem flag_mon (n k) {V W : AddSubgroup A} (h : V ≤ W) :
    s.flag n V k ≤ s.flag n W k :=
  inf_le_inf le_rfl (AddSubgroup.comap_mono (s.series_mon _ _ h))

theorem flag_incr {n} {V : AddSubgroup A} (h : ClosedR (s.S n) V) :
    Monotone (s.flag n V) := by
  apply monotone_nat_of_le_succ
  intro k x hx
  exact ⟨hx.1,s.push_mem (s.series_cl h k) hx.2⟩

theorem flag_cl {n} {V : AddSubgroup A} (h : ClosedR (s.S n) V) (k : ℕ) :
    ClosedR (s.D n) (s.flag n V k) :=
  (closed_self _).meet (s.trace_cl ((s.series_cl h k).smaller (s.ds _)))

theorem reflect_walk {n p} (g : s.Good n 1 p) (k : ℕ)
    {V W : AddSubgroup A} (hv : ClosedR (s.D (n+k)) V) (hw : ClosedR (s.D (n+k)) W)
    (pv : p*s.walk n k 1 ∈ V) (pw : p*s.walk n k 1 ∈ W)
    (he : ∀ x ∈ s.D n, s.walk n k x ∈ V → s.walk n k x ∈ W) :
    ∀ z ∈ principal (s.walk n k 1) (s.D (n+k)), z ∈ V → z ∈ W := by
  induction k generalizing V W with
  | zero =>
    intro z hz
    exact he z (principal_le (s.D n).one_mem hz)
  | succ k ih =>
    apply (g k).reflect _ _ hv hw pv pw
    have pre (U : AddSubgroup A) (hu : ClosedR (s.D (n+k+1)) U) :
        ClosedR (s.D (n+k)) (U.comap (s.push (n+k))) := by
      intro x hx y hy
      obtain ⟨c,hc,he⟩ := s.pushed _ x y hy
      change s.push (n+k) (x*y) ∈ U
      rw [he]
      exact hu hx hc
    refine ih (pre V hv) (pre W hw) ?_ ?_ he
    · change s.push (n+k) (p * s.walk n k 1) ∈ V
      rw [s.mult]; exact pv
    · change s.push (n+k) (p * s.walk n k 1) ∈ W
      rw [s.mult]; exact pw

theorem depth_reflect {n p w} (g : s.Good n w p) {V W : AddSubgroup A}
    (hv : ClosedR (s.S n) V) (pv : p*w ∈ V)
    (he : ∀ k, ∀ z ∈ principal (s.walk n k w) (s.D (n+k)),
      z ∈ s.series n V k → z ∈ s.series n W k)
    {z k} (hz : s.Depth n w k z) (vz : z ∈ V) : z ∈ W := by
  induction k generalizing n w z V W with
  | zero => exact he 0 z hz vz
  | succ k ih =>
    obtain ⟨a,ha,z,hz,rfl⟩ := hz
    obtain ⟨va,vz⟩ := s.split g hv pv ha hz vz
    have hm : ∀ l, ∀ x ∈ principal (s.walk (n+1) l (s.push n w)) (s.D (n+1+l)),
        x ∈ s.series (n+1) (s.next n V) l → x ∈ s.series (n+1) (s.next n W) l := by
      intro l
      have e := he (l+1)
      rw [s.walk_succ,s.series_succ,s.series_succ,show n+(l+1)=n+1+l by omega] at e
      exact e
    have hw := ih (s.good_succ g) (s.next_closed _ _) (s.next_p hv pv) hm hz vz
    exact W.add_mem (he 0 _ ha va) (s.put_mem hw)

theorem detect {n p} (g : s.Good n 1 p) {V W : AddSubgroup A}
    (hv : InWindow (s.S n) (principal p (s.S n)) (s.S n).toAddSubgroup V)
    (hw : InWindow (s.S n) (principal p (s.S n)) (s.S n).toAddSubgroup W)
    (he : ∀ k, s.flag n V k ≤ s.flag n W k) : V ≤ W := by
  have pv : p * 1 ∈ V := by rw [mul_one]; exact hv.1 (principal_self _)
  have pw : p * 1 ∈ W := by rw [mul_one]; exact hw.1 (principal_self _)
  intro z hz
  obtain ⟨k,hk⟩ := s.depth (i := n) (hv.2.1 hz)
  apply s.depth_reflect g hv.2.2 pv _ hk hz
  intro l
  exact s.reflect_walk g l ((s.series_cl hv.2.2 l).smaller (s.ds _))
    ((s.series_cl hw.2.2 l).smaller (s.ds _)) (s.series_p hv.2.2 pv l) (s.series_p hw.2.2 pw l)
    (fun x hx h => (he l (show x ∈ s.flag n V l from ⟨hx,h⟩)).2)

theorem cyclic {n p} (g : s.Good n 1 p) : Cyclic (s.S n) p := by
  intro f mf w
  have h : Noeth (s.D n) ⊥ (s.D n).toAddSubgroup := s.reg n
  obtain ⟨d,hd⟩ := h.grid (fun i j => s.flag n (f i) j)
    (fun i j => ⟨bot_le,inf_le_left,s.flag_cl (w i).2.2 j⟩)
    (fun _ _ _ le => s.flag_mon _ _ (mf le)) (fun i => s.flag_incr (w i).2.2)
  exact ⟨d,fun m hm => le_antisymm (mf hm)
    (s.detect g (w m) (w d) (fun k => (hd m hm k).ge))⟩

end RingResearch.Infinite.Stair
