import Ordered.Bijection
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Card

/-! # The full length polynomial, its support, and all the holes -/
namespace Ordered

open Polynomial

variable {m d n : ℕ}

theorem play_count (hd : d ≤ m) : Nat.card (PlaysAt m (2*d+1)) = catalan d := by
  rw [Nat.card_congr (dyckEquiv hd).symm, Nat.card_eq_fintype_card]
  exact DyckWord.card_dyckWord_semilength_eq_catalan d

theorem play_count_binomial (hd : d ≤ m) :
    Nat.card (PlaysAt m (2*d+1)) = (2*d).choose d / (d+1) := by
  rw [play_count hd, catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]

noncomputable instance (m : ℕ) : Fintype (Plays m) := Fintype.ofEquiv _ (allEquiv m)

/-- Sum over complete position lists, with no identification of commuting moves. -/
noncomputable def P (m : ℕ) : ℕ[X] := ∑ l : Plays m, X ^ l.val.length

theorem length_polynomial (m : ℕ) :
    P m = ∑ d ∈ Finset.range (m+1), (catalan d : ℕ[X]) * X^(2*d+1) := by
  unfold P
  rw [← (allEquiv m).sum_comp, Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range (fun d => (catalan d : ℕ[X]) * X^(2*d+1))]
  apply Finset.sum_congr rfl
  intro d _
  change (∑ p : Dyck d.val, (X : ℕ[X]) ^ (fromFamily m ⟨d,p⟩).val.length) = _
  simp only [family_length, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show Fintype.card (Dyck d.val) = catalan d.val from
    DyckWord.card_dyckWord_semilength_eq_catalan _]

theorem catalan_pos (d : ℕ) : 0 < catalan d := by
  have := Nat.centralBinom_pos d
  rw [← succ_mul_catalan_eq_centralBinom] at this
  exact Nat.pos_of_mul_pos_left this

theorem odd_spectrum : n ∈ S (initial m) ↔ ∃ d ≤ m, n = 2*d+1 := by
  constructor
  · rintro ⟨l,h,rfl⟩
    obtain ⟨p,hp,rfl⟩ := encode_onto h
    exact ⟨_,hp,encode_length p hp⟩
  · rintro ⟨d,h,rfl⟩
    have hp : 0 < Fintype.card (Dyck d) := by
      rw [show Fintype.card (Dyck d) = catalan d from
        DyckWord.card_dyckWord_semilength_eq_catalan _]
      exact catalan_pos d
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp hp
    exact ⟨_, (dyckEquiv h p).property⟩

/-- Already the three-letter word with paper indices (2,2,3) is sharp. -/
theorem sharp : S [1,1,2] = {1,3} := by
  change S (initial 1) = _
  ext n
  rw [odd_spectrum, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨d,h,e⟩
    omega
  · intro h
    exact ⟨n/2,by omega,by omega⟩

def holes (w : Word) : Set ℕ :=
  {n | n ∉ S w ∧ (∃ a ∈ S w, a < n) ∧ ∃ b ∈ S w, n < b}

theorem holes_initial (m : ℕ) :
    holes (initial m) = Set.range (fun x : Fin m => 2*(x.val+1)) := by
  ext n
  simp only [holes,Set.mem_setOf_eq,odd_spectrum,Set.mem_range]
  constructor
  · rintro ⟨hn,⟨a,⟨k,hk,ea⟩,ha⟩,⟨b,⟨d,hd,eb⟩,hb⟩⟩
    have ne : n ≠ 2*(n/2)+1 := fun he => hn ⟨_,by omega,he⟩
    exact ⟨⟨n/2-1,by omega⟩,by simp only; omega⟩
  · rintro ⟨x,rfl⟩
    refine ⟨?_,⟨1,⟨0,by omega,rfl⟩,by omega⟩,⟨2*m+1,⟨m,le_rfl,rfl⟩,by omega⟩⟩
    rintro ⟨d,h,e⟩
    omega

theorem holes_count (m : ℕ) : (holes (initial m)).ncard = m := by
  rw [holes_initial,Set.ncard_range_of_injective, Nat.card_eq_fintype_card,Fintype.card_fin]
  intro a b e
  apply Fin.ext
  dsimp only at e
  omega

end Ordered
