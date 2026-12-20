module

public import RingResearch.ACFirst

@[expose] public section


/-!
# Coefficient extraction and differentiation as additive graphs
-/

namespace RingResearch.Infinite
variable {A F : Type} [Ring A] [Field F] {u : F →+* A} {K L : Subfield F}
  {B E : Subring A} {T : A} {V : AddSubgroup A}

def Sends (G : AddSubgroup (A × A)) (x y : A) := (x,y) ∈ G

namespace Sends
variable {G : AddSubgroup (A × A)} {x y z w : A}

theorem zero (G : AddSubgroup (A × A)) : Sends G 0 0 := G.zero_mem

theorem add (a : Sends G x y) (b : Sends G z w) : Sends G (x+z) (y+w) := G.add_mem a b

theorem sub (a : Sends G x y) (b : Sends G z w) : Sends G (x-z) (y-w) := G.sub_mem a b

theorem add0 (a : Sends G x y) (b : Sends G z 0) : Sends G (x+z) y := by
  simpa only [add_zero] using a.add b

theorem add' (a : Sends G x 0) (b : Sends G z w) : Sends G (x+z) w := by
  simpa only [zero_add] using a.add b

theorem sum {s : Finset ℕ} {p q : ℕ → A} (h : ∀ i ∈ s, Sends G (p i) (q i)) :
    Sends G (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem unique (a : Sends G x y) (b : Sends G x w) (f : Functional G) : y = w :=
  f.eq a b rfl

end Sends

def sendsTo (G : AddSubgroup (A × A)) (V : AddSubgroup A) : AddSubgroup A where
  carrier := {x | ∃ y ∈ V, Sends G x y}
  zero_mem' := ⟨0,V.zero_mem,Sends.zero _⟩
  add_mem' := by
    rintro x z ⟨y,hy,gy⟩ ⟨w,hw,gw⟩
    exact ⟨_,V.add_mem hy hw,gy.add gw⟩
  neg_mem' := by
    rintro x ⟨y,hy,gy⟩
    exact ⟨-y,V.neg_mem hy,G.neg_mem gy⟩

theorem Sends.mem {G : AddSubgroup (A × A)} {x y : A} (h : Sends G x y) (f : Functional G)
    (hv : x ∈ sendsTo G V) : y ∈ V := by
  obtain ⟨z,hz,e⟩ := hv
  rwa [h.unique e f]

structure Chart (u : F →+* A) (K L : Subfield F) (T : A) (B E : Subring A)
    extends Normal u L T B E where
  t : F
  kl : K ≤ L
  kt : ∀ c ∈ K, u c*T = T*u c
  frame : Frame E (scalar u K) B
  slice : Slice E (u t) T

def pick (B : Subring A) (u : F →+* A) (L : Subfield F) (T : A) (j : ℕ) :=
  coords B u L T (fun e => if j = e then u.toAddMonoidHom else 0)

def scan (B : Subring A) (u : F →+* A) (L : Subfield F) (T : A) (D : F →+ F) :=
  coords B u L T (fun e => (AddMonoidHom.mulLeft (T^e)).comp (u.toAddMonoidHom.comp D))

theorem pick.term {b f} (hb : b ∈ B) (j e : ℕ) (hf : f ∈ L) :
    Sends (pick B u L T j) (b*T^e*u f) (if j=e then b*u f else 0) := by
  have h := coords.term (H := fun i => if j=i then u.toAddMonoidHom else 0)
    (u := u) (T := T) hb e hf
  unfold Sends pick
  split
  · next a => rw [ite_eq_left a] at h; exact h
  · next a => rw [ite_eq_right a,AddMonoidHom.zero_apply,mul_zero] at h; exact h

theorem pick.base {b} (hb : b ∈ B) (j : ℕ) :
    Sends (pick B u L T j) b (if j=0 then b else 0) := by
  simpa using pick.term (T := T) (u := u) hb j 0 L.one_mem

theorem scan.term {b f} (hb : b ∈ B) (D : F →+ F) (e : ℕ) (hf : f ∈ L) :
    Sends (scan B u L T D) (b*T^e*u f) (b*T^e*u (D f)) := by
  rw [mul_assoc b _ (u (D f))]
  exact coords.term hb e hf

namespace Chart
variable [Nontrivial A] [CharZero F] (r : Chart u K L T B E)
include r

theorem pick_fun (j) : Functional (pick B u L T j) := by
  refine coords.functional r.frame r.kl r.field r.slice r.kt ?_
  intro i c _ f _
  split <;> simp

theorem scan_fun {D : F →+ F} (lin : ∀ c ∈ K, ∀ f ∈ L, D (c*f) = c * D f) :
    Functional (scan B u L T D) := by
  refine coords.functional r.frame r.kl r.field r.slice r.kt ?_
  intro i c hc f hf
  change T^i*u (D (c*f)) = u c * (T^i*u (D f))
  rw [lin c hc f hf,map_mul,← mul_assoc,← mul_assoc,
    (Commute.pow_right (show Commute (u c) T from r.kt _ hc) i).eq]

end Chart
end RingResearch.Infinite
