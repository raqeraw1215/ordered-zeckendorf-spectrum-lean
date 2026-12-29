import Ordered.Catalan

/-! # The complete length distribution from every triangular state -/
namespace Ordered
open DyckStep

variable {d h i j m : ℕ} {s : Steps}

theorem step_counts (s : Steps) : s.count U + s.count D = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih => cases a <;> simp <;> omega

theorem Fits.length (f : Fits i j s) : s.length = 2*s.count U + (j-i) := by
  have e := f.2.2 0
  simp at e
  have := step_counts s
  obtain ⟨_,b,_⟩ := f
  omega

private def prepend (a : DyckStep) : Steps ↪ Steps :=
  ⟨(a :: ·),fun _ _ e => (List.cons.inj e).2⟩

/-- Starting at height h, take d up-steps, never go below zero, end at zero. -/
def ballot : ℕ → ℕ → Finset Steps
  | 0, 0 => {[]}
  | h+1, 0 => (ballot h 0).map (prepend D)
  | 0, d+1 => (ballot 1 d).map (prepend U)
  | h+1, d+1 => (ballot (h+2) d).map (prepend U) ∪
      (ballot h (d+1)).map (prepend D)
termination_by h d => (d,h)

private theorem prep_mem {a : DyckStep} {t : Finset Steps} :
    s ∈ t.map (prepend a) ↔ ∃ r ∈ t, a :: r = s := by
  rw [Finset.mem_map]; rfl

private theorem nil_prep {a : DyckStep} {t : Finset Steps} :
    [] ∉ t.map (prepend a) := by simp [prepend]

private theorem cons_prep {a b : DyckStep} {t : Finset Steps} :
    a :: s ∈ t.map (prepend b) ↔ b = a ∧ s ∈ t := by
  simp [prepend,and_comm]

theorem ballot_mem (di : d ≤ i) :
    s ∈ ballot h d ↔ Fits i (i+h) s ∧ s.count U = d := by
  induction s generalizing i d h with
  | nil =>
    cases d <;> cases h <;> rw [ballot] <;> simp [-Finset.mem_map,nil_prep]
  | cons a s ih =>
    have up (d h : ℕ) (hd : d+1 ≤ i) :
        s ∈ ballot (h+1) d ↔ Fits (i-1) (i+h) s ∧ s.count U = d := by
      rw [ih (i := i-1) (by omega),show i-1+(h+1) = i+h by omega]
    cases a with
    | U =>
      rw [fits_up (by omega),List.count_cons_self]
      cases d with
      | zero => cases h <;> rw [ballot] <;> simp [-Finset.mem_map,cons_prep]
      | succ d =>
        have pi : 0 < i := by omega
        cases h with
        | zero => rw [ballot]; simpa [-Finset.mem_map,cons_prep,pi] using up d 0 di
        | succ h => rw [ballot]; simpa [-Finset.mem_map,cons_prep,pi] using up d (h+1) di
    | D =>
      rw [fits_down]
      cases h with
      | zero => cases d <;> rw [ballot] <;> simp [-Finset.mem_map,cons_prep]
      | succ h =>
        have lt : i < i+(h+1) := by omega
        have e := ih (h := h) di
        cases d <;> rw [ballot] <;>
          simpa [-Finset.mem_map,cons_prep,lt,show i+(h+1)-1 = i+h by omega] using e

theorem ballot_card (h d : ℕ) :
    (ballot h d).card + (2*d+h).choose (d+h+1) = (2*d+h).choose d := by
  induction d generalizing h with
  | zero =>
    induction h with
    | zero => rw [ballot]; simp
    | succ h ih =>
      rw [ballot,Finset.card_map]
      simpa [Nat.choose_eq_zero_of_lt] using ih
  | succ d ih =>
    induction h with
    | zero =>
      rw [ballot,Finset.card_map, Nat.add_zero, Nat.add_zero,show 2*(d+1) = 2*d+1+1 by omega,
        Nat.choose_succ_succ' (2*d+1) (d+1),Nat.choose_succ_succ' (2*d+1) d]
      have := ih 1
      omega
    | succ h hh =>
      have dis : Disjoint ((ballot (h+2) d).map (prepend U))
          ((ballot h (d+1)).map (prepend D)) := by
        rw [Finset.disjoint_left]
        rintro s a b
        obtain ⟨r,_,rfl⟩ := prep_mem.mp a
        simp [-Finset.mem_map,cons_prep] at b
      rw [ballot,Finset.card_union_of_disjoint dis,Finset.card_map,Finset.card_map,
        Nat.add_succ (2*(d+1)) h,Nat.choose_succ_succ' (2*(d+1)+h) (d+1+(h+1)),
        Nat.choose_succ_succ' (2*(d+1)+h) d]
      have a := ih (h+2)
      rw [show 2*d+(h+2)=2*(d+1)+h by omega,
          show d+(h+2)+1=d+1+(h+1)+1 by omega] at a
      rw [show d+1+(h+1)=d+1+h+1 by omega] at a ⊢
      omega

abbrev TrianglePlays (m i j n : ℕ) :=
  {l : Script // Complete (state m i j) l ∧ l.length = n}

noncomputable def ballotEquiv (di : d ≤ i) (jm : i+h ≤ m) :
    ↥(ballot h d) ≃ TrianglePlays m i (i+h) (2*d+h+1) :=
  Equiv.ofBijective (fun s =>
    let g := (ballot_mem di).mp s.property
    ⟨code i (i+h) s.val, ⟨_,realize (by omega) jm g.1,finish_terminal _⟩,
      by rw [code_length,g.1.length,g.2];omega⟩) (by
    constructor
    · intro a b e
      exact Subtype.ext (code_injective (by omega) ((ballot_mem di).mp a.property).1
        ((ballot_mem di).mp b.property).1
        (congrArg (fun l : TrianglePlays m i (i+h) (2*d+h+1) => l.val) e))
    · rintro ⟨l,a,b⟩
      obtain ⟨s,g,rfl⟩ := decode (by omega) jm a
      rw [code_length,g.length] at b
      exact ⟨⟨s,(ballot_mem di).mpr ⟨g,by omega⟩⟩,rfl⟩)

/-- The reflection-principle formula, proved here by Pascal recursion. -/
theorem ballot_count (di : d ≤ i) (jm : i+h ≤ m) :
    Nat.card (TrianglePlays m i (i+h) (2*d+h+1)) =
      (2*d+h).choose d - (2*d+h).choose (d+h+1) := by
  rw [Nat.card_congr (ballotEquiv di jm).symm,Nat.card_eq_fintype_card,Fintype.card_coe]
  have := ballot_card h d
  omega

theorem ballot_nonempty (h d : ℕ) : (ballot h d).Nonempty := by
  induction d generalizing h with
  | zero =>
    induction h with
    | zero => rw [ballot]; exact ⟨[],by simp⟩
    | succ h ih =>
      obtain ⟨s,e⟩ := ih
      rw [ballot]
      exact ⟨_,prep_mem.mpr ⟨s,e,rfl⟩⟩
  | succ d ih =>
    obtain ⟨s,e⟩ := ih (h+1)
    cases h with
    | zero =>
      rw [ballot]
      exact ⟨_,prep_mem.mpr ⟨s,e,rfl⟩⟩
    | succ h =>
      rw [ballot]
      exact ⟨_,Finset.mem_union_left _ (prep_mem.mpr ⟨s,e,rfl⟩)⟩

theorem triangle_spectrum (jm : i+h ≤ m) (n : ℕ) :
    n ∈ S (state m i (i+h)) ↔ ∃ d ≤ i, n = 2*d+h+1 := by
  constructor
  · rintro ⟨l,hc,rfl⟩
    obtain ⟨s,g,rfl⟩ := decode (by omega) jm hc
    exact ⟨_,g.1,by rw [code_length,g.length];omega⟩
  · rintro ⟨d,di,rfl⟩
    obtain ⟨s,e⟩ := ballot_nonempty h d
    exact ⟨_,(ballotEquiv di jm ⟨s,e⟩).property⟩

end Ordered
