import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# The position-labelled ordered game
An entry `i` denotes the positive paper index `i + 1`. Hence every list is
valid, even the empty list. Positions count from the left, starting at zero.
-/
namespace Ordered

abbrev Word := List ℕ
abbrev Script := List ℕ

def F (i : ℕ) : ℕ := Nat.fib (i + 2)
@[simp] theorem F_zero : F 0 = 1 := rfl
@[simp] theorem F_one : F 1 = 2 := rfl
theorem F_add (i : ℕ) : F (i+2) = F i + F (i+1) := Nat.fib_add_two
theorem F_pos (i : ℕ) : 0 < F i := Nat.fib_pos.mpr (by omega)
theorem F_mono : StrictMono F := Nat.fib_add_two_strictMono

def value : Word → ℕ
  | [] => 0
  | i :: s => F i + value s

def phi : Word → ℕ
  | [] => 0
  | i :: s => F i * (s.length + 1) + phi s

/-- At storage index 1 the truncated subtraction implements splitting twos. -/
inductive Rule : ℕ → ℕ → Word → Prop
  | ones : Rule 0 0 [1]
  | merge (i : ℕ) : Rule i (i+1) [i+2]
  | split (i : ℕ) : Rule (i+1) (i+1) [i-1,i+2]
  | swap {i j : ℕ} (h : j < i) : Rule i j [j,i]

inductive Move : Word → ℕ → Word → Prop
  | here {x y r s} (h : Rule x y r) : Move (x :: y :: s) 0 (r ++ s)
  | next {p s t} (x : ℕ) (h : Move s p t) : Move (x :: s) (p+1) (x :: t)

inductive Walk : Word → Script → Word → Prop
  | nil (w) : Walk w [] w
  | cons {w u v i l} (h : Move w i u) (t : Walk u l v) : Walk w (i :: l) v

def Terminal (w : Word) : Prop := ∀ ⦃i v⦄, ¬ Move w i v
def Complete (w : Word) (l : Script) : Prop := ∃ v, Walk w l v ∧ Terminal v
def S (w : Word) : Set ℕ := {n | ∃ l, Complete w l ∧ l.length = n}

variable {a b c i j : ℕ} {r s t u v w : Word} {l k : Script}

theorem Rule.unique (h : Rule a b r) (g : Rule a b s) : r = s := by
  cases h <;> cases g <;> first | rfl | omega

theorem Rule.eligible (h : Rule a b r) : b ≤ a + 1 := by cases h <;> omega

theorem Move.unique (h : Move w i u) (g : Move w i v) : u = v := by
  induction h generalizing v with
  | here h => cases g with | here g => rw [h.unique g]
  | next x h ih => cases g with | next _ g => rw [ih g]

theorem Move.left (s : Word) (h : Move w i v) :
    Move (s ++ w) (s.length + i) (s ++ v) := by
  induction s with
  | nil => simpa using h
  | cons x s ih =>
    rw [List.length_cons, Nat.succ_add]
    exact .next x ih

theorem Move.right (h : Move w i v) (s : Word) : Move (w ++ s) i (v ++ s) := by
  induction h with
  | here h => rw [List.append_assoc]; exact .here h
  | next x _ ih => exact .next x ih

theorem Walk.single (h : Move w i v) : Walk w [i] v := .cons h (.nil _)

theorem Walk.append (h : Walk w l u) (g : Walk u k v) : Walk w (l ++ k) v := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h (ih g)

theorem Walk.unique (h : Walk w l u) (g : Walk w l v) : u = v := by
  induction h generalizing v with
  | nil => cases g; rfl
  | cons h _ ih =>
    cases g with
    | cons f g => cases h.unique f; exact ih g

theorem Walk.left (s : Word) (h : Walk w l v) :
    Walk (s ++ w) (l.map (s.length + ·)) (s ++ v) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (h.left s) ih

theorem Walk.right (h : Walk w l v) (s : Word) : Walk (w ++ s) l (v ++ s) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (h.right s) ih

theorem value_append (s t : Word) : value (s ++ t) = value s + value t := by
  induction s <;> simp_all [value, Nat.add_assoc]

theorem phi_append (s t : Word) :
    phi (s ++ t) = phi s + value s * t.length + phi t := by
  induction s with
  | nil => simp [phi, value]
  | cons x s ih =>
    simp only [List.cons_append, phi, List.length_append, ih, value, Nat.add_mul,
      Nat.mul_add, Nat.mul_one]
    omega

theorem F_split (i : ℕ) : F (i-1) + F (i+2) = F (i+1) + F (i+1) := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [Nat.succ_sub_one, F_add (i+1), F_add i]
    omega

theorem Rule.stats (h : Rule a b r) :
    value r = value [a,b] ∧ phi r < phi [a,b] ∧
    r.length ≤ 2 ∧ 1 ≤ r.length := by
  cases h with
  | ones => decide
  | merge =>
    have := F_pos a
    simp only [value, phi, List.length_cons, List.length_nil, F_add, Nat.mul_add,
      Nat.mul_one, Nat.mul_zero]
    omega
  | split i =>
    have := F_split i
    have : F (i-1) < F (i+1) := F_mono (by omega)
    simp only [value, phi, List.length_cons, List.length_nil, Nat.mul_add,
      Nat.mul_one, Nat.mul_zero]
    omega
  | swap h =>
    have := F_mono h
    simp only [value, phi, List.length_cons, List.length_nil, Nat.mul_add,
      Nat.mul_one, Nat.mul_zero]
    omega

theorem Move.stats (h : Move w i v) :
    value v = value w ∧ phi v < phi w ∧ v.length ≤ w.length ∧ w.length ≤ v.length + 1 := by
  induction h with
  | @here x y r s h =>
    obtain ⟨he,hp,hl,hl'⟩ := h.stats
    change value (r ++ s) = value ([x,y] ++ s) ∧ phi (r ++ s) < phi ([x,y] ++ s) ∧
      (r ++ s).length ≤ ([x,y] ++ s).length ∧ ([x,y] ++ s).length ≤ (r ++ s).length + 1
    simp only [value_append, phi_append, List.length_append, he, List.length_cons, List.length_nil]
    refine ⟨trivial, ?_⟩
    omega
  | @next p s t x _ ih =>
    have : F x * (t.length + 1) ≤ F x * (s.length + 1) :=
      Nat.mul_le_mul_left (F x) (Nat.succ_le_succ ih.2.2.1)
    simp only [value, phi, List.length_cons]
    omega

theorem Move.decrease (h : Move w i v) : phi v < phi w := h.stats.2.1
theorem termination : WellFounded (fun v w => ∃ i, Move w i v) :=
  Subrelation.wf (fun ⟨_,h⟩ => h.decrease) (measure phi).wf

theorem Walk.stats (h : Walk w l v) :
    value v = value w ∧ phi v + l.length ≤ phi w ∧ w.length ≤ v.length + l.length := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    have := h.stats
    rw [List.length_cons]
    omega

theorem completion (w : Word) : ∃ l, Complete w l := by
  induction w using termination.induction with
  | h w ih =>
    by_cases hn : Terminal w
    · exact ⟨[], w, .nil _, hn⟩
    · unfold Terminal at hn
      push_neg at hn
      obtain ⟨i,v,m⟩ := hn
      obtain ⟨l,z,t,e⟩ := ih v ⟨i,m⟩
      exact ⟨i :: l,z,.cons m t,e⟩

theorem spectrum_nonempty (w : Word) : (S w).Nonempty := by
  obtain ⟨l,h⟩ := completion w
  exact ⟨_,l,h,rfl⟩

theorem spectrum_finite (w : Word) : (S w).Finite := by
  apply (Set.finite_range (fun i : Fin (phi w + 1) => (i : ℕ))).subset
  rintro _ ⟨l,⟨v,h,_⟩,rfl⟩
  have := h.stats
  exact ⟨⟨l.length, by omega⟩, rfl⟩

end Ordered
