module

public import RingResearch.ACTower

@[expose] public section


/-!
# Intersections with the finite stages and successive kernels
-/

namespace RingResearch.Infinite.Tower
variable {A : Type} [Ring A] (r : Tower A)

theorem strip {i j w z} (hij : i ≤ j) (hw : w ∈ r.D i) (nw : w ≠ 0)
    (hz : z ∈ r.S i) (hm : w*z ∈ r.D j) : z ∈ r.D j := by
  obtain ⟨n,hn⟩ := hz
  induction n generalizing i j w z with
  | zero => exact r.inc hij hn
  | succ n ih =>
    obtain ⟨d,hd,t,ht,rfl⟩ := hn
    have wi : w*r.X i ∈ r.D (i+1) :=
      (r.D _).mul_mem (r.inc (Nat.le_succ _) hw) (r.xin _)
    have ni := (r.clean (i+1)).prod (r.inc (Nat.le_succ _) hw) (r.xin _) nw (r.xne _)
    have hi : (w*r.X i)*t ∈ r.D j := by
      rw [mul_add,← mul_assoc] at hm
      simpa using (r.D _).sub_mem hm (r.inc hij ((r.D _).mul_mem hw hd))
    rcases eq_or_lt_of_le hij with h | h
    · subst j
      have nt := ih le_rfl wi ni (r.inc (Nat.le_succ _) hi) ht
      obtain ⟨e,he,eqn⟩ := r.normal i _ hw
      have h₁ := hi
      rw [eqn,mul_assoc] at h₁
      have heq : (w*r.X i)*t = 0 := by
        rw [eqn,mul_assoc]
        exact r.apart _ _ ((r.D _).mul_mem he nt) h₁
      have h₂ := (r.clean _ wi nt heq).resolve_left ni
      rwa [h₂,mul_zero,add_zero]
    · have nt := ih h wi ni hi ht
      exact (r.D _).add_mem (r.inc hij hd) ((r.D _).mul_mem (r.inc h (r.xin i)) nt)

theorem dec_bound {i k z} (hz : z ∈ r.S i) (hd : z ∈ r.D (i+(k+1))) :
    ∃ a ∈ r.D i, ∃ t ∈ r.S (i+1), t ∈ r.D (i+1+k) ∧ a + r.X i * t = z := by
  obtain ⟨a,ha,t,ht,rfl⟩ := r.dec i hz
  refine ⟨a,ha,t,ht,r.strip (Nat.le_add_right _ _) (r.xin i) (r.xne i) ht ?_,rfl⟩
  rw [show i+1+k=i+(k+1) by omega]
  simpa using (r.D _).sub_mem hd (r.inc (Nat.le_add_right _ _) ha)

theorem disjoint {i t} (ht : t ∈ r.S (i+1)) (h : r.X i * t ∈ r.D i) :
    r.X i * t = 0 :=
  r.apart _ _ (r.strip le_rfl (r.xin i) (r.xne i) ht (r.inc (Nat.le_succ _) h)) h

theorem unique {i d e} (hd : d ∈ r.D i) (he : e ∈ r.D i)
    {t u} (ht : t ∈ r.S (i+1)) (hu : u ∈ r.S (i+1))
    (h : d + r.X i * t = e + r.X i * u) : d = e := by
  have h₁ : r.X i * (u-t) = d-e := by
    rw [mul_sub]
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [add_comm,h]
  have h₂ := r.disjoint ((r.S _).sub_mem hu ht) (h₁.symm ▸ (r.D _).sub_mem hd he)
  exact sub_eq_zero.mp (h₁.symm.trans h₂)

def pref : ℕ → A
  | 0 => 1
  | i+1 => pref i * r.X i

theorem pref_in (i) : r.pref i ∈ r.D i := by
  induction i with
  | zero => exact (r.D _).one_mem
  | succ i ih => exact (r.D _).mul_mem (r.inc (Nat.le_succ _) ih) (r.xin _)

theorem pref_ne (i) : r.pref i ≠ 0 := by
  induction i with
  | zero => intro h; exact r.xne 0 (by rw [← one_mul (r.X 0),show (1:A) = 0 from h,zero_mul])
  | succ i ih =>
    exact (r.clean _).prod (r.inc (Nat.le_succ _) (r.pref_in i)) (r.xin _) ih (r.xne i)

theorem pref_tail {i t} (ht : t ∈ r.S i) : r.pref i * t ∈ r.S 0 := by
  induction i generalizing t with
  | zero => simpa [pref] using ht
  | succ i ih =>
    rw [pref,mul_assoc]
    exact ih (r.tail i ht)

theorem pref_mem (i) : r.pref i ∈ r.S 0 := by
  simpa using r.pref_tail (r.S i).one_mem

theorem nested {i j} (h : i ≤ j) : r.S i ≤ r.S j :=
  monotone_nat_of_le_succ r.sn h

theorem decomposition (i) {x} (hx : x ∈ r.S 0) :
    ∃ d ∈ r.D i, ∃ t ∈ r.S (i+1), d + r.pref (i+1)*t = x := by
  induction i with
  | zero =>
    simpa only [pref,one_mul] using r.dec 0 hx
  | succ i ih =>
    obtain ⟨d,hd,t,ht,rfl⟩ := ih
    obtain ⟨e,he,u,hu,rfl⟩ := r.dec (i+1) ht
    refine ⟨d+r.pref (i+1)*e,(r.D _).add_mem (r.inc (Nat.le_succ _) hd)
      ((r.D _).mul_mem (r.pref_in _) he),u,hu,?_⟩
    rw [show r.pref (i+1+1) = r.pref (i+1)*r.X (i+1) from rfl,mul_add,mul_assoc,add_assoc]

theorem last {i t} (ht : t ∈ r.S (i+1)) :
    ∃ u ∈ r.S (i+1), r.pref (i+1) * t = r.X i * u := by
  obtain ⟨b,hb,h⟩ := r.normal i _ (r.pref_in i)
  exact ⟨b*t,(r.S _).mul_mem (r.ds _ hb) ht,by rw [pref,h,mul_assoc]⟩

end RingResearch.Infinite.Tower
