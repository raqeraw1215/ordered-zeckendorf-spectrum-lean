import Ordered.Spectrum
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Nat.Fib.Zeckendorf

/-! # Arbitrary merge targets and the entire standard spectrum -/
namespace Ordered

def ones (n : ℕ) : Word := List.replicate n 0

@[simp] theorem length_ones (n : ℕ) : (ones n).length = n := List.length_replicate ..
@[simp] theorem value_ones (n : ℕ) : value (ones n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change value (0 :: ones n) = _
    rw [value, F_zero, ih, Nat.add_comm]

theorem ones_add (n m : ℕ) : ones (n+m) = ones n ++ ones m :=
  List.replicate_add ..

variable {w u v : Word} {l k : Script} {i j n : ℕ}

/-- A walk in which every single step shortens the word by one. -/
inductive Merges : Word → Script → Word → Prop
  | nil (w) : Merges w [] w
  | cons {w u v i l} (m : Move w i u) (d : w.length = u.length+1)
      (g : Merges u l v) : Merges w (i :: l) v

theorem merges_iff (h : Walk w l u) : Merges w l u ↔ u.length + l.length = w.length := by
  constructor
  · intro g
    clear h
    induction g with
    | nil => simp
    | cons _ _ _ ih => rw [List.length_cons]; omega
  · induction h with
    | nil => exact fun _ => .nil _
    | cons m h ih =>
      rw [List.length_cons]
      intro e
      have := m.stats
      have := h.stats
      exact .cons m (by omega) (ih (by omega))

def Build (w : Word) : Prop := ∃ l, Merges (ones (value w)) l w

theorem Merges.walk (g : Merges w l u) : Walk w l u := by
  induction g with
  | nil => exact .nil _
  | cons m _ _ ih => exact .cons m ih

theorem Build.append (a : Build w) (b : Build u) : Build (w ++ u) := by
  obtain ⟨l,g⟩ := a
  obtain ⟨k,h⟩ := b
  have p := (merges_iff g.walk).mp g
  have q := (merges_iff h.walk).mp h
  rw [length_ones] at p q
  unfold Build
  rw [value_append, ones_add]
  have t := (g.walk.right (ones (value u))).append (h.walk.left w)
  refine ⟨_, (merges_iff t).mpr ?_⟩
  simp only [List.length_append, List.length_map, length_ones]
  omega

theorem Build.finish (a : Build w) (m : Move w i u) (d : w.length = u.length+1) :
    Build u := by
  obtain ⟨_,g⟩ := a
  have p := (merges_iff g.walk).mp g
  unfold Build
  rw [m.stats.1]
  refine ⟨_, (merges_iff (g.walk.append (.single m))).mpr ?_⟩
  rw [List.length_append, List.length_singleton]
  omega

theorem build_single : ∀ i, Build [i]
  | 0 => ⟨[],.nil _⟩
  | 1 => ⟨[0], .cons (.here .ones) rfl (.nil _)⟩
  | i+2 => ((build_single i).append (build_single (i+1))).finish
      (.here (s := []) (.merge i)) rfl

/-- Every word of value n can be built using only merges from n ones. -/
theorem build_all (w : Word) : Build w := by
  induction w with
  | nil => exact ⟨[],.nil _⟩
  | cons i _ ih => exact (build_single i).append ih

/-- Replace a prefix by merges. The resulting lengths along a given play
drop by one at a non-merge and by zero at a merge. -/
theorem suffix_fill (h : Walk w l v) (t : Terminal v) (lo : value w ≤ n + v.length)
    (hi : n + w.length ≤ value w + l.length) : n ∈ S (ones (value w)) := by
  induction h with
  | nil w =>
    obtain ⟨p,g⟩ := build_all w
    refine ⟨p,⟨_,g.walk,t⟩,?_⟩
    have := (merges_iff g.walk).mp g
    rw [length_ones] at this
    rw [List.length_nil] at hi
    omega
  | @cons w u v i k m h ih =>
    rw [List.length_cons] at hi
    by_cases eq : n + w.length = value w + (k.length+1)
    · obtain ⟨p,g⟩ := build_all w
      refine ⟨_,⟨_,g.walk.append (.cons m h),t⟩,?_⟩
      have := (merges_iff g.walk).mp g
      rw [length_ones] at this
      rw [List.length_append,List.length_cons]
      omega
    · have := m.stats
      rw [← m.stats.1]
      exact ih t (by omega) (by omega)

theorem terminal_gap (t : Terminal (i :: j :: w)) : i+2 ≤ j := by
  by_contra! h
  rcases lt_trichotomy i j with lt | eq | gt
  · have : j = i+1 := by omega
    subst j
    exact t (.here (.merge i))
  · subst j
    cases i with
    | zero => exact t (.here .ones)
    | succ i => exact t (.here (.split i))
  · exact t (.here (.swap gt))

theorem terminal_chain (t : Terminal w) : w.IsChain (fun a b => a+2 ≤ b) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    cases w with
    | nil => simp
    | cons j w =>
      have g := terminal_gap t
      have h := ih (fun _ _ m => t (.next i m))
      simp [g,h]

theorem normal_form (t : Terminal w) :
    (value w).zeckendorf = (w.map (· + 2)).reverse := by
  have h : ((w.map (· + 2)).reverse).IsZeckendorfRep := by
    rw [List.IsZeckendorfRep, ← List.reverse_cons, List.isChain_reverse]
    refine List.IsChain.cons' ?_ ?_
    · rw [List.isChain_map]
      exact (terminal_chain t).imp (by intro a b h; unfold flip; omega)
    · cases w <;> simp [flip]
  have he : (((w.map (· + 2)).reverse).map Nat.fib).sum = value w := by
    rw [List.map_reverse, List.sum_reverse, List.map_map]
    clear h t
    induction w <;> simp_all [value, F]
  exact he ▸ Nat.zeckendorf_sum_fib h

def Z (n : ℕ) : ℕ := n.zeckendorf.length

theorem terminal_length (t : Terminal w) : Z (value w) = w.length := by
  simp [Z, normal_form t]

theorem standard_lower (a : i ∈ S (ones n)) : n - Z n ≤ i := by
  obtain ⟨l,⟨v,h,t⟩,rfl⟩ := a
  have hv := terminal_length t
  rw [h.stats.1,value_ones] at hv
  have := h.stats.2.2
  rw [length_ones] at this
  omega

theorem standard_fill (a : j ∈ S (ones n)) (lo : n - Z n ≤ i) (hi : i ≤ j) :
    i ∈ S (ones n) := by
  obtain ⟨l,⟨v,h,t⟩,rfl⟩ := a
  have hv := terminal_length t
  rw [h.stats.1,value_ones] at hv
  simpa only [value_ones] using suffix_fill (n := i) h t
    (by rw [value_ones]; omega) (by rw [value_ones,length_ones]; omega)

/-- The exact interval, with an attained maximum and the usual minimum. -/
theorem standard_interval (n : ℕ) :
    ∃ M ∈ S (ones n), ∀ i, i ∈ S (ones n) ↔ n - Z n ≤ i ∧ i ≤ M := by
  obtain ⟨M,h,g⟩ := (spectrum_finite (ones n)).exists_maximal (spectrum_nonempty _)
  refine ⟨M,h,fun i => ⟨fun a => ⟨standard_lower a,?_⟩,fun x => standard_fill h x.1 x.2⟩⟩
  exact le_of_not_gt fun lt => (not_le.mpr lt) (g a lt.le)

end Ordered
