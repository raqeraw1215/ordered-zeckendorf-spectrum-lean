import Ordered.Conventions

/-!
# Bridge to the public positive-index specification

The two definitions in the first section are from Google DeepMind's
formal-papers-2025, arxiv/2508.20222/Papers/arxiv_2508_20222/Game.lean,
revision 2b76adaaed316373e74e4d8467083fc1f8d8b6c7, Apache-2.0.
They are placed in a new namespace. The imports and the proofs below
are specific to this project. See THIRD_PARTY.md and LICENSES/Apache-2.0.txt.

Source paper attribution (adapted work). Ivan Bortnovskyi, Michael Lucas,
Steven J. Miller, Iana Vranesko, Ren Watson and Cameron White,
"The Ordered Zeckendorf Game", https://arxiv.org/abs/2508.20222.
Copyright © 2025–2026 the authors. CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/legalcode.
The upstream definitions are an AI-generated Lean adaptation.
Provided without warranties. No endorsement by the authors is implied.
-/
namespace Ordered.Upstream

-- Begin upstream definitions.
inductive MoveKind : Type
  | merge
  | mergeOnes
  | split
  | splitTwos
  | switch
  deriving DecidableEq, Repr

/-- Performing move rule `kind` at `0`-based index `p` transforms state `s` into state `t`. -/
def StepAt (kind : MoveKind) (p : ℕ) (s t : List ℕ) : Prop :=
  match kind with
  | .merge => ∃ pre post i, 1 ≤ i ∧ p = pre.length ∧
      s = pre ++ [i, i + 1] ++ post ∧ t = pre ++ [i + 2] ++ post
  | .mergeOnes => ∃ pre post, p = pre.length ∧
      s = pre ++ [1, 1] ++ post ∧ t = pre ++ [2] ++ post
  | .split => ∃ pre post i, 2 < i ∧ p = pre.length ∧
      s = pre ++ [i, i] ++ post ∧ t = pre ++ [i - 2, i + 1] ++ post
  | .splitTwos => ∃ pre post, p = pre.length ∧
      s = pre ++ [2, 2] ++ post ∧ t = pre ++ [1, 3] ++ post
  | .switch => ∃ pre post i j, 1 ≤ j ∧ j < i ∧ p = pre.length ∧
      s = pre ++ [i, j] ++ post ∧ t = pre ++ [j, i] ++ post
-- End upstream definitions.

variable {w v : Word} {p : ℕ}

theorem contextual {a b : ℕ} {r : Word} (h : PaperRule a b r) (l s : Word) :
    PaperMove (l ++ [a,b] ++ s) l.length (l ++ r ++ s) := by
  induction l with
  | nil => exact .here h
  | cons x _ ih => exact .next x ih

theorem of_step {k} (h : StepAt k p w v) : PaperMove w p v := by
  cases k with
  | merge =>
    obtain ⟨l,s,i,e,rfl,rfl,rfl⟩ := h
    exact contextual (.merge e) l s
  | mergeOnes =>
    obtain ⟨l,s,rfl,rfl,rfl⟩ := h
    exact contextual .ones l s
  | split =>
    obtain ⟨l,s,i,e,rfl,rfl,rfl⟩ := h
    exact contextual (.split e) l s
  | splitTwos =>
    obtain ⟨l,s,rfl,rfl,rfl⟩ := h
    exact contextual .twos l s
  | switch =>
    obtain ⟨l,s,i,j,e,f,rfl,rfl,rfl⟩ := h
    exact contextual (.swap e f) l s

theorem to_step (m : PaperMove w p v) : ∃ k, StepAt k p w v := by
  induction m with
  | @here a b r s h =>
    cases h with
    | ones => exact ⟨.mergeOnes,[],s,rfl,rfl,rfl⟩
    | merge e => exact ⟨.merge,[],s,_,e,rfl,rfl,rfl⟩
    | twos => exact ⟨.splitTwos,[],s,rfl,rfl,rfl⟩
    | split e => exact ⟨.split,[],s,_,e,rfl,rfl,rfl⟩
    | swap e f => exact ⟨.switch,[],s,_,_,e,f,rfl,rfl,rfl⟩
  | next x _ ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k,?_⟩
    cases k with
    | merge | split =>
      obtain ⟨l,s,i,e,rfl,rfl,rfl⟩ := h
      exact ⟨x :: l,s,i,e,rfl,rfl,rfl⟩
    | mergeOnes | splitTwos =>
      obtain ⟨l,s,rfl,rfl,rfl⟩ := h
      exact ⟨x :: l,s,rfl,rfl,rfl⟩
    | switch =>
      obtain ⟨l,s,i,j,e,f,rfl,rfl,rfl⟩ := h
      exact ⟨x :: l,s,i,j,e,f,rfl,rfl,rfl⟩

/-- Same position and same output, in the indexing of the source paper. -/
theorem step_iff : Move w p v ↔ ∃ k, StepAt k p (indices w) (indices v) := by
  rw [move_iff_paper]
  exact ⟨to_step,fun ⟨_,e⟩ => of_step e⟩

end Ordered.Upstream
