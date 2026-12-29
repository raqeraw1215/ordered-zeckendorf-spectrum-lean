import Ordered.Paths
import Ordered.Triangle

/-! # From moves at specified positions to actual Mathlib Dyck words -/
namespace Ordered
open DyckStep

variable {i j d m : ℕ} {s : Steps} {l : Script}

/-- Realize the steps, including the final merge. -/
theorem realize (ij : i ≤ j) (jm : j ≤ m) (h : Fits i j s) :
    Walk (state m i j) (code i j s) (finish m) := by
  induction s generalizing i j with
  | nil =>
    obtain rfl := fits_nil.mp h
    exact .single (final_move jm)
  | cons a s ih =>
    cases a with
    | U =>
      obtain ⟨hi,g⟩ := (fits_up ij).mp h
      exact .cons (up_move hi ij jm) (ih (by omega) jm g)
    | D =>
      obtain ⟨hi,g⟩ := fits_down.mp h
      exact .cons (down_move hi jm) (ih (by omega) (by omega) g)

/-- Conversely every complete script decodes, regardless of its length. -/
theorem decode (ij : i ≤ j) (jm : j ≤ m) (h : Complete (state m i j) l) :
    ∃ s, Fits i j s ∧ code i j s = l := by
  induction l generalizing i j with
  | nil =>
    obtain ⟨v,g,t⟩ := h
    cases g
    exact (state_live ij jm t).elim
  | cons p l ih =>
    obtain ⟨v,g,t⟩ := h
    cases g with
    | cons a b =>
      rcases (state_moves ij jm).mp a with ⟨hi,rfl,rfl⟩|⟨lt,hp,rfl⟩|⟨rfl,rfl,rfl⟩
      · obtain ⟨s,hs,e⟩ := ih (i := i-1) (by omega) jm ⟨_,b,t⟩
        exact ⟨U :: s, (fits_up ij).mpr ⟨hi,hs⟩, by rw [code,e]⟩
      · subst p
        obtain ⟨s,hs,e⟩ := ih (i := i) (j := j-1) (by omega) (by omega) ⟨_,b,t⟩
        exact ⟨D :: s, fits_down.mpr ⟨lt,hs⟩, by rw [code,e]⟩
      · cases b with
        | nil => exact ⟨[],fits_nil.mpr rfl,rfl⟩
        | cons g => exact (finish_terminal _ g).elim

abbrev Dyck (d : ℕ) := {p : DyckWord // p.semilength = d}
abbrev Plays (m : ℕ) := {l : Script // Complete (initial m) l}
abbrev PlaysAt (m n : ℕ) := {l : Script // Complete (initial m) l ∧ l.length = n}

theorem dyck_fits (p : DyckWord) (h : p.semilength ≤ m) : Fits m m p.toList :=
  fits_root.mpr ⟨h,p.count_U_eq_count_D,p.count_D_le_count_U⟩

def encode (m : ℕ) (p : DyckWord) (h : p.semilength ≤ m) : Plays m := by
  refine ⟨code m m p.toList, ?_⟩
  rw [start]
  exact ⟨finish m,realize le_rfl le_rfl (dyck_fits p h),finish_terminal m⟩

theorem encode_length (p : DyckWord) (h : p.semilength ≤ m) :
    (encode m p h).val.length = 2*p.semilength + 1 := by
  rw [p.two_mul_semilength_eq_length]
  exact code_length ..

theorem encode_unique {p q : DyckWord} {h : p.semilength ≤ m} {g : q.semilength ≤ m}
    (e : (encode m p h).val = (encode m q g).val) : p = q :=
  DyckWord.ext (code_injective le_rfl (dyck_fits _ h) (dyck_fits _ g) e)

theorem encode_onto (a : Complete (initial m) l) :
    ∃ p : DyckWord, ∃ h : p.semilength ≤ m, (encode m p h).val = l := by
  rw [start] at a
  obtain ⟨s,f,e⟩ := decode le_rfl le_rfl a
  obtain ⟨b,c,d⟩ := fits_root.mp f
  exact ⟨⟨s,c,d⟩, b, e⟩

/-- Exact length version of the bijection. Its forward map is the
position-by-position function `code`. -/
noncomputable def dyckEquiv (hd : d ≤ m) : Dyck d ≃ PlaysAt m (2*d+1) :=
  Equiv.ofBijective (fun p =>
    let h := p.property.le.trans hd
    ⟨(encode m p.val h).val, (encode m p.val h).property,
      (encode_length _ h).trans (by rw [p.property])⟩) (by
    constructor
    · intro p q h
      exact Subtype.ext (encode_unique (m := m) (p := p.val) (q := q.val)
        (h := p.property.le.trans hd) (g := q.property.le.trans hd) (congrArg (fun x : PlaysAt m (2*d+1) => x.val) h))
    · rintro ⟨l,a,b⟩
      obtain ⟨p,h,e⟩ := encode_onto a
      have g := encode_length p h
      rw [e,b] at g
      exact ⟨⟨p,by omega⟩,Subtype.ext e⟩)

/-- All lengths together, graded by semilength. -/
abbrev Family (m : ℕ) := Σ d : Fin (m+1), Dyck d.val

def fromFamily (m) (x : Family m) : Plays m :=
  encode m x.2.val (x.2.property.le.trans (Nat.le_of_lt_succ x.1.isLt))

theorem family_length (m) (x : Family m) : (fromFamily m x).val.length = 2*x.1.val+1 :=
  (encode_length x.2.val _).trans (by rw [x.2.property])

noncomputable def allEquiv (m) : Family m ≃ Plays m :=
  Equiv.ofBijective (fromFamily m) (by
    constructor
    · rintro ⟨d,⟨p,hp⟩⟩ ⟨e,⟨q,hq⟩⟩ he
      have eq : p = q := encode_unique (m := m)
        (h := hp.le.trans (Nat.le_of_lt_succ d.isLt))
        (g := hq.le.trans (Nat.le_of_lt_succ e.isLt)) (congrArg Subtype.val he)
      subst q
      have : d = e := Fin.ext (hp.symm.trans hq)
      subst e
      rfl
    · rintro ⟨l,a⟩
      obtain ⟨p,h,e⟩ := encode_onto a
      exact ⟨⟨⟨p.semilength,Nat.lt_succ_of_le h⟩,⟨p,rfl⟩⟩,Subtype.ext e⟩)

end Ordered
