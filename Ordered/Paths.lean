import Ordered.Game
import Mathlib.Combinatorics.Enumerative.DyckWord

/-! # Admissible suffixes of Dyck words, with their positional scripts -/
namespace Ordered
open DyckStep

abbrev Steps := List DyckStep

/-- One up-step decreases i, one down-step decreases j. The last position
records the final merge and is not a letter of the Dyck word. -/
def code (i j : ℕ) : Steps → Script
  | [] => [i]
  | U :: s => (i-1) :: code (i-1) j s
  | D :: s => j :: code i (j-1) s

def Fits (i j : ℕ) (s : Steps) : Prop :=
  s.count U ≤ i ∧ i + s.count D = j + s.count U ∧
  ∀ k : ℕ, i + (s.take k).count D ≤ j + (s.take k).count U

variable {i j m : ℕ} {s t : Steps}

@[simp] theorem code_length (i j) (s : Steps) : (code i j s).length = s.length + 1 := by
  induction s generalizing i j with
  | nil => rfl
  | cons a s ih => cases a <;> simp [code,ih]

@[simp] theorem fits_nil : Fits i j [] ↔ i = j := by
  simp [Fits]
  omega

theorem fits_up (ij : i ≤ j) : Fits i j (U :: s) ↔ 0 < i ∧ Fits (i-1) j s := by
  simp only [Fits,List.count_cons_self, List.count_cons_of_ne (show U ≠ D by decide)]
  constructor
  · rintro ⟨x,y,h⟩
    refine ⟨by omega,by omega,by omega,fun k => ?_⟩
    specialize h (k+1)
    simp at h
    omega
  · rintro ⟨hi,x,y,h⟩
    refine ⟨by omega,by omega,?_⟩
    rintro (_|k)
    · simpa
    · specialize h k
      simp
      omega

theorem fits_down : Fits i j (D :: s) ↔ i < j ∧ Fits i (j-1) s := by
  simp only [Fits,List.count_cons_self,List.count_cons_of_ne (show D ≠ U by decide)]
  constructor
  · rintro ⟨x,y,h⟩
    have a := h 1
    simp at a
    refine ⟨by omega,x,by omega,fun k => ?_⟩
    specialize h (k+1)
    simp at h
    omega
  · rintro ⟨hi,x,y,h⟩
    refine ⟨x,by omega,?_⟩
    rintro (_|k)
    · simpa using hi.le
    · specialize h k
      simp
      omega

theorem fits_root : Fits m m s ↔ s.count U ≤ m ∧ s.count U = s.count D ∧
    ∀ k, (s.take k).count D ≤ (s.take k).count U := by
  simp [Fits,eq_comm]

theorem code_injective (ij : i ≤ j) (a : Fits i j s) (b : Fits i j t)
    (e : code i j s = code i j t) : s = t := by
  have len := congrArg List.length e
  simp only [code_length] at len
  induction s generalizing i j t with
  | nil => cases t with
    | nil => rfl
    | cons _ _ => rw [List.length_cons, List.length_nil] at len; omega
  | cons x s ih =>
    cases t with
    | nil => rw [List.length_nil,List.length_cons] at len; omega
    | cons y t =>
      simp only [List.length_cons] at len
      cases x <;> cases y <;> simp only [code,List.cons.injEq] at e
      · rw [fits_up ij] at a b
        exact congrArg (U :: ·) (ih (by omega) a.2 b.2 e.2 (by omega))
      · rw [fits_down] at b; omega
      · rw [fits_down] at a; omega
      · rw [fits_down] at a b
        exact congrArg (D :: ·) (ih (by omega) a.2 b.2 e.2 (by omega))

end Ordered
