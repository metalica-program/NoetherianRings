module

public import RingResearch.NHAcc
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public section


/-!
# Chain conditions on additive subgroups of an ambient ring

All subrings act on the right. The other side is handled in the
opposite ambient ring. This avoids choices of scalar tower instances.
-/

namespace RingResearch.Infinite
open Height MulOpposite

variable {A : Type} [Ring A]

def times (v : A) (V : AddSubgroup A) : AddSubgroup A :=
  V.map (AddMonoidHom.mulLeft v)

theorem in_times {v x : A} {V : AddSubgroup A} :
    x ∈ times v V ↔ ∃ t ∈ V, v * t = x := AddSubgroup.mem_map

def principal (v : A) (T : Subring A) : AddSubgroup A := times v T.toAddSubgroup

theorem in_principal {v x : A} {T : Subring A} :
    x ∈ principal v T ↔ ∃ t ∈ T, v * t = x := in_times

theorem principal_self {v : A} (T : Subring A) : v ∈ principal v T :=
  in_principal.mpr ⟨1,T.one_mem,mul_one v⟩

theorem principal_le {v : A} {T : Subring A} (hv : v ∈ T) :
    principal v T ≤ T.toAddSubgroup := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := in_principal.mp hx
  exact T.mul_mem hv ht

def ClosedR (T : Subring A) (V : AddSubgroup A) : Prop :=
  ∀ ⦃x⦄, x ∈ V → ∀ ⦃y⦄, y ∈ T → x*y ∈ V

theorem ClosedR.princ {T : Subring A} {V : AddSubgroup A} (hv : ClosedR T V)
    {v} (h : v ∈ V) : principal v T ≤ V := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := in_principal.mp hx
  exact hv h ht

theorem closed_princ (T : Subring A) (v : A) : ClosedR T (principal v T) := by
  intro x hx y hy
  obtain ⟨t,ht,rfl⟩ := in_principal.mp hx
  exact in_principal.mpr ⟨t*y,T.mul_mem ht hy,(mul_assoc _ _ _).symm⟩

theorem ClosedR.smaller {T S : Subring A} {V : AddSubgroup A} (hv : ClosedR T V)
    (h : S ≤ T) : ClosedR S V := fun _ hx _ hy => hv hx (h hy)

theorem ClosedR.join {T : Subring A} {U V : AddSubgroup A} (hu : ClosedR T U)
    (hv : ClosedR T V) : ClosedR T (U ⊔ V) := by
  intro x hx t ht
  obtain ⟨u,h₁,v,h₂,rfl⟩ := AddSubgroup.mem_sup.mp hx
  exact AddSubgroup.mem_sup.mpr ⟨_,hu h₁ ht,_,hv h₂ ht,(add_mul _ _ _).symm⟩

theorem ClosedR.meet {T : Subring A} {U V : AddSubgroup A} (hu : ClosedR T U)
    (hv : ClosedR T V) : ClosedR T (U ⊓ V) :=
  fun _ hx _ hy => ⟨hu hx.1 hy,hv hx.2 hy⟩

theorem ClosedR.pre {T : Subring A} {U : AddSubgroup A} (hu : ClosedR T U)
    (x : A) : ClosedR T (U.comap (AddMonoidHom.mulLeft x)) := by
  intro y hy t ht
  change x * (y * t) ∈ U
  rw [← mul_assoc]
  exact hu hy ht

theorem closed_self (T : Subring A) : ClosedR T T.toAddSubgroup :=
  fun _ hx _ hy => T.mul_mem hx hy

def InWindow (T : Subring A) (U V W : AddSubgroup A) :=
  U ≤ W ∧ W ≤ V ∧ ClosedR T W

def Noeth (T : Subring A) (U V : AddSubgroup A) :=
  ∀ f : ℕ → AddSubgroup A, Monotone f → (∀ i, InWindow T U V (f i)) → Stops f

def Regular (T : Subring A) := Noeth T ⊥ T.toAddSubgroup

def Cyclic (T : Subring A) (x : A) := Noeth T (principal x T) T.toAddSubgroup

theorem Noeth.wf {T : Subring A} {U V : AddSubgroup A} (h : Noeth T U V) :
    WellFoundedGT {W : AddSubgroup A // InWindow T U V W} := by
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro f
  obtain ⟨i,hi⟩ := h (fun n => (f n).val) (fun _ _ le => f.monotone le)
    (fun n => (f n).property)
  exact ⟨i,fun n hn => Subtype.ext (hi n hn)⟩

theorem Noeth.grid {T : Subring A} {U V : AddSubgroup A} (h : Noeth T U V)
    (f : ℕ → ℕ → AddSubgroup A) (w : ∀ i j, InWindow T U V (f i j))
    (hf : ∀ j, Monotone (fun i => f i j)) (hg : ∀ i, Monotone (f i)) :
    ∃ n, ∀ m, n ≤ m → ∀ j, f n j = f m j := by
  have := h.wf
  let g (i j : ℕ) : {W : AddSubgroup A // InWindow T U V W} := ⟨f i j,w i j⟩
  obtain ⟨n,hn⟩ := stop_grid g (fun j _ _ le => hf j le) (fun i _ _ le => hg i le)
  exact ⟨n,fun m hm j => congrArg Subtype.val (hn m hm j)⟩

theorem Noeth.transfer {T : Subring A} {U V G H : AddSubgroup A}
    (h : Noeth T U V) (le : U ≤ G) (le' : H ≤ V) : Noeth T G H :=
  fun f hf w => h f hf fun i =>
    ⟨le.trans (w i).1,(w i).2.1.trans le',(w i).2.2⟩

theorem regular_of_cyclic (T : Subring A)
    (h : ∀ p ∈ T, p ≠ 0 → Cyclic T p) : Regular T := by
  intro f hf w
  by_cases ex : ∃ n, ∃ x ∈ f n, x ≠ 0
  · obtain ⟨n,x,hx,nx⟩ := ex
    apply stop_tail (d := n)
    apply h x ((w n).2.1 hx) nx _ (fun _ _ a => hf (Nat.add_le_add_left a n))
    exact fun j => ⟨((w n).2.2.princ hx).trans (hf (Nat.le_add_right n j)),(w _).2⟩
  · refine ⟨0,fun n _ => le_antisymm (hf (Nat.zero_le _)) ?_⟩
    intro z hz
    by_cases h : z = 0
    · rw [h]; exact (f 0).zero_mem
    · exact (ex ⟨n,z,hz,h⟩).elim

end RingResearch.Infinite
