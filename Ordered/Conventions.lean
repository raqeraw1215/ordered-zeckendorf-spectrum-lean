import Ordered.Game

/-! # Correspondence with positive paper indices
This file gives a second, literal five-rule specification and verifies the
position-labelled transition relation in both directions. -/
namespace Ordered

def indices (w : Word) : Word := w.map (· + 1)
def positive (s : Word) : Prop := ∀ i ∈ s, 0 < i

variable {w u v r s : Word} {i j : ℕ}

theorem indices_surj (h : positive s) : ∃ w, indices w = s := by
  induction s with
  | nil => exact ⟨[],rfl⟩
  | cons a s ih =>
    obtain ⟨w,e⟩ := ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))
    have := h a List.mem_cons_self
    exact ⟨(a-1) :: w, by change (a-1+1) :: indices w = _; rw [e, Nat.sub_add_cancel this]⟩

theorem indices_inj : Function.Injective indices := by
  intro w u e
  have inv : ∀ s, (indices s).map (· - 1) = s := by
    intro s
    simp [indices,Function.comp_def]
  rw [← inv w,← inv u,e]

theorem indices_positive (w) : positive (indices w) := by
  simp [positive,indices]

inductive PaperRule : ℕ → ℕ → Word → Prop
  | ones : PaperRule 1 1 [2]
  | merge {i} (h : 1 ≤ i) : PaperRule i (i+1) [i+2]
  | twos : PaperRule 2 2 [1,3]
  | split {i} (h : 3 ≤ i) : PaperRule i i [i-2,i+1]
  | swap {i j} (pos : 1 ≤ j) (h : j < i) : PaperRule i j [j,i]

inductive PaperMove : Word → ℕ → Word → Prop
  | here {a b r s} (m : PaperRule a b r) : PaperMove (a :: b :: s) 0 (r ++ s)
  | next {p s t} (a : ℕ) (m : PaperMove s p t) : PaperMove (a :: s) (p+1) (a :: t)

theorem Rule.indices_rule (h : Rule i j r) : PaperRule (i+1) (j+1) (indices r) := by
  cases h with
  | ones => exact .ones
  | merge => exact .merge (by omega)
  | split a =>
    cases a with
    | zero => exact .twos
    | succ a => exact .split (by omega)
  | swap h => exact .swap (by omega) (by omega)

theorem paper_rule_back (h : PaperRule (i+1) (j+1) r) :
    ∃ s, Rule i j s ∧ r = indices s := by
  cases h with
  | ones => exact ⟨_,.ones,rfl⟩
  | merge => exact ⟨_,.merge _,rfl⟩
  | twos => exact ⟨_,.split 0,rfl⟩
  | split h =>
    obtain _|_|k := i
    · omega
    · omega
    exact ⟨_,.split (k+1),rfl⟩
  | swap _ h => exact ⟨_,.swap (by omega),rfl⟩

theorem Move.toPaper (h : Move w i v) : PaperMove (indices w) i (indices v) := by
  induction h with
  | here h =>
    unfold indices
    rw [List.map_append]
    exact .here h.indices_rule
  | next _ _ ih => exact .next _ ih

theorem paper_move_back (h : PaperMove (indices w) i v) :
    ∃ u, Move w i u ∧ v = indices u := by
  induction w generalizing i v with
  | nil => cases h
  | cons a w ih =>
    change PaperMove ((a+1) :: indices w) i v at h
    cases w with
    | nil =>
      cases h with
      | next _ m => cases m
    | cons b s =>
      change PaperMove ((a+1) :: (b+1) :: indices s) i v at h
      cases h with
      | here h =>
        obtain ⟨r,g,rfl⟩ := paper_rule_back h
        exact ⟨_,.here g, by simp [indices]⟩
      | next _ h =>
        obtain ⟨u,g,rfl⟩ := ih h
        exact ⟨_,.next _ g,rfl⟩

theorem move_iff_paper : Move w i v ↔ PaperMove (indices w) i (indices v) := by
  refine ⟨Move.toPaper,fun h => ?_⟩
  obtain ⟨u,g,e⟩ := paper_move_back h
  exact indices_inj e ▸ g

end Ordered
