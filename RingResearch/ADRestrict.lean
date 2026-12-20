module

public import RingResearch.ADKernel

@[expose] public section


/-!
# Restriction raises finite dimension by at most dim B + 1

Each S-submodule is replaced by the largest T-submodule it contains.
The remaining part is killed by X. This is uniform in the quotient
and permits induction on the dimension measured over T.
-/

namespace RingResearch.Infinite.Restrict
open Set Order Filter

variable {A : Type} [Ring A] {T S B : Subring A} {X p : A} {b n : ℕ}
  (r : Restrict T S B X) (d : Dim B ⊥ B.toAddSubgroup b)
  (nt : Cyclic T p)

include r d nt

theorem restrict_dim {U V : AddSubgroup A}
    (u : InWindow T (principal p T) T.toAddSubgroup U)
    (vt : V ≤ T.toAddSubgroup) (h : Dim T U V n) :
    Dim S U V (b+n+1) := by
  induction n generalizing U V with
  | _ =>
    unfold Dim
    rw [Nat.cast_succ,← succ_eq_add_one]
    apply dev_iff.mpr
    intro f hf
    let g (i : ℕ) : Win T U V := ⟨core T (f i).val,le_core u.2.2 (f i).property.1,
      (core_le T _).trans (f i).property.2.1,closed_core _ _⟩
    have mg : Antitone g := fun _ _ le => core_mono T (show (f _).val ≤ (f _).val from hf le)
    apply (dev_iff.mp h g mg).mono
    intro i hi
    rw [below_succ_iff]
    apply Dim.to_icc
    let lo := (f (i+1)).val
    let up := (f i).val
    let L := (g (i+1)).val
    let H := (g i).val
    have low : L ≤ lo := core_le T _
    have high : H ≤ up := core_le T _
    have lh : L ≤ H := mg i.le_succ
    have uh : InWindow T (principal p T) T.toAddSubgroup H :=
      ⟨u.1.trans (g i).property.1,(g i).property.2.1.trans vt,(g i).property.2.2⟩
    have hu : Dim S H up b := by
      apply r.kernel_dim d nt uh ((f i).property.2.1.trans vt)
      intro z hz y hy
      rw [mul_assoc]
      exact (f i).property.2.2 hz (r.inside (in_principal.mpr ⟨y,hy,rfl⟩))
    apply Dim.split (uh.2.2.smaller r.st)
    · refine Dim.transfer (U := L) (V := H) ?_ (le_inf low lh) inf_le_right
      first
      | rw [Nat.cast_succ,← succ_eq_add_one,below_succ_iff] at hi
        rename_i k ih
        exact ih (U := L) (V := H)
          ⟨u.1.trans (g (i+1)).property.1,(g (i+1)).property.2.1.trans vt,(g (i+1)).property.2.2⟩
          uh.2.1 (Dim.from_icc hi)
      | rw [Nat.cast_zero] at hi
        have ss : Subsingleton (Icc (g (i+1)) (g i)) :=
          hi.resolve_right (fun ⟨_,e,_⟩ => not_lt_zero e)
        have eq : L = H := congrArg (fun z : Icc (g (i+1)) (g i) => z.val.val)
          (ss.elim ⟨g (i+1),le_rfl,lh⟩ ⟨g i,lh,le_rfl⟩)
        rw [eq]
        exact Dim.same S H _
    · apply Dim.transfer (U := H) (V := up) _ le_sup_right (sup_le le_rfl high)
      exact hu.mono (by omega)

theorem small_restrict (h : SmallC T p) :
    FinW S (principal p T) T.toAddSubgroup := by
  by_cases pt : p ∈ T
  · obtain ⟨n,hn⟩ := h
    exact ⟨_,r.restrict_dim d nt ⟨le_rfl,principal_le pt,closed_princ _ _⟩ le_rfl hn⟩
  · have emp : IsEmpty (Win S (principal p T) T.toAddSubgroup) :=
      ⟨fun w => pt (w.property.2.1 (w.property.1 (principal_self _)))⟩
    exact ⟨0,dev_subsingleton _ _⟩

end RingResearch.Infinite.Restrict
