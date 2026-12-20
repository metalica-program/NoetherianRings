module

public import RingResearch.ACMirror

@[expose] public section


/-!
# Finite depth in a tower and the two possible orientations

For the ordinary right action, push sends a to a*X and put is the identity.
For the opposite action, push is the identity and put sends z to z*X.
-/

namespace RingResearch.Infinite

structure Stair (A : Type) [Ring A] where
  D : ℕ → Subring A
  S : ℕ → Subring A
  X : ℕ → A
  push : ℕ → A →+ A
  put : ℕ → A →+ A
  chi : ℕ → ℕ → A
  reg : ∀ i, Regular (D i)
  ds : ∀ i, D i ≤ S i
  dn : ∀ i, D i ≤ D (i+1)
  sn : ∀ i, S i ≤ S (i+1)
  xin : ∀ i, X i ∈ D (i+1)
  stage : ∀ i, ∀ z ∈ S (i+1), put i (push i 1 * z) ∈ S i
  dec : ∀ i, ∀ z ∈ S i, ∃ a ∈ D i, ∃ b ∈ S (i+1), a + put i (push i 1 * b) = z
  bounded : ∀ i, ∀ z ∈ S i, ∃ k, z ∈ D (i+k)
  finite_dec : ∀ i k, ∀ z ∈ S i, z ∈ D (i+(k+1)) →
    ∃ a ∈ D i, ∃ b ∈ S (i+1), b ∈ D (i+1+k) ∧ a + put i (push i 1 * b) = z
  advance : ∀ i, push i 1 ∈ D (i+1)
  mult : ∀ i a b, push i (a*b) = a * push i b
  normal : ∀ i, ∀ d ∈ D i, ∃ c ∈ D (i+1), push i d = push i 1 * c
  factor : ∀ i a b, put i (push i a * b) = a * put i (push i 1 * b)
  back : ∀ i z, push i (put i z) = z * X i
  first : ∀ i, chi i (i+1) = X i
  cin : ∀ a i, a < i → chi a i ∈ D i
  move : ∀ a i, a < i → ∀ z, put i z * chi a i = put i (z * chi a (i+1))

namespace Stair
variable {A : Type} [Ring A] (s : Stair A)

theorem mult_one (i) (x : A) : s.push i x = x * s.push i 1 := by
  simpa using s.mult i x 1

theorem push_in {i} {x} (hx : x ∈ s.D i) : s.push i x ∈ s.D (i+1) := by
  rw [s.mult_one]; exact (s.D _).mul_mem (s.dn _ hx) (s.advance _)

theorem pushed (i) (x d : A) (hd : d ∈ s.D i) :
    ∃ c ∈ s.D (i+1), s.push i (x*d) = s.push i x * c := by
  obtain ⟨c,hc,h⟩ := s.normal i d hd
  exact ⟨c,hc,by rw [s.mult,h,← mul_assoc,← s.mult_one]⟩

theorem in_new {i} {w a : A} (ha : a ∈ principal w (s.D i)) :
    s.push i a ∈ principal (s.push i w) (s.D (i+1)) := by
  obtain ⟨d,hd,rfl⟩ := in_principal.mp ha
  obtain ⟨c,hc,he⟩ := s.pushed i w d hd
  exact in_principal.mpr ⟨c,hc,he.symm⟩

def Depth (i : ℕ) (w : A) : ℕ → A → Prop
  | 0, y => y ∈ principal w (s.D i)
  | k+1, y => ∃ a ∈ principal w (s.D i), ∃ z, Depth (i+1) (s.push i w) k z ∧ a + s.put i z = y

theorem depth_of_bound (w : A) {i k} {x : A} (hx : x ∈ s.S i) (hd : x ∈ s.D (i+k)) :
    s.Depth i w k (w*x) := by
  induction k generalizing i x w with
  | zero => exact in_principal.mpr ⟨x,hd,rfl⟩
  | succ k ih =>
    obtain ⟨a,ha,b,hb,db,rfl⟩ := s.finite_dec i k x hx hd
    refine ⟨w*a,in_principal.mpr ⟨a,ha,rfl⟩,s.push i w * b,ih (s.push i w) hb db,?_⟩
    rw [s.factor,mul_add]

theorem depth {i} {x : A} (hx : x ∈ s.S i) : ∃ k, s.Depth i 1 k x := by
  obtain ⟨k,hk⟩ := s.bounded i x hx
  exact ⟨k,by simpa only [one_mul] using s.depth_of_bound 1 hx hk⟩

theorem depth_mul {i w k z a} (h : s.Depth i w k z) (hi : a < i) :
    s.Depth i w k (z * s.chi a i) := by
  induction k generalizing i w z with
  | zero => exact closed_princ _ _ h (s.cin a i hi)
  | succ k ih =>
    obtain ⟨x,hx,y,hy,rfl⟩ := h
    exact ⟨_,closed_princ _ _ hx (s.cin a i hi),_,ih hy (by omega),by rw [add_mul,s.move a i hi]⟩

def next (i : ℕ) (V : AddSubgroup A) : AddSubgroup A :=
  core (s.S (i+1)) (V.comap (s.put i))

theorem next_mono (i) : Monotone (s.next i) :=
  fun _ _ h => core_mono _ (AddSubgroup.comap_mono h)

theorem next_closed (i) (V : AddSubgroup A) : ClosedR (s.S (i+1)) (s.next i V) :=
  closed_core _ _

theorem put_mem {i} {V : AddSubgroup A} {z} (h : z ∈ s.next i V) :
    s.put i z ∈ V := core_le (s.S (i+1)) (V.comap (s.put i)) h

theorem push_mem {i} {V : AddSubgroup A} (h : ClosedR (s.S i) V) {z} (hz : z ∈ V) :
    s.push i z ∈ s.next i V := by
  intro t ht
  change s.put i (s.push i z * t) ∈ V
  rw [s.factor]
  exact h hz (s.stage _ _ ht)

end Stair
end RingResearch.Infinite
