import Ordered.Local

/-! # Connectivity by local replacements, and the gap theorem -/
namespace Ordered

variable {w u v z : Word} {l k t : Script} {i j : ℕ}

/-- Replace a nonempty block of at most three moves by another such block.
The two blocks run between the same words. The suffix is literally shared.
The second constructor allows any common legal prefix. -/
inductive Change : Word → Script → Script → Prop
  | block {w u p q t} (a : Walk w p u) (b : Walk w q u) (s : Complete u t)
      (hp : 1 ≤ p.length ∧ p.length ≤ 3) (hq : 1 ≤ q.length ∧ q.length ≤ 3) :
      Change w (p ++ t) (q ++ t)
  | under {w u i p q} (m : Move w i u) (h : Change u p q) :
      Change w (i :: p) (i :: q)

/-- A finite chain, including the trivial chain at a complete play. -/
inductive Chain (w : Word) : Script → Script → Prop
  | refl {p} (h : Complete w p) : Chain w p p
  | single {p q} (h : Change w p q) : Chain w p q
  | trans {p q r} (h : Chain w p q) (g : Chain w q r) : Chain w p r

theorem Complete.prepend (h : Complete u k) (p : Walk w l u) : Complete w (l ++ k) := by
  obtain ⟨v,f,e⟩ := h
  exact ⟨v,p.append f,e⟩

theorem Complete.cons (h : Complete u k) (m : Move w i u) : Complete w (i :: k) :=
  h.prepend (.single m)

theorem Complete.mem (h : Complete w l) : l.length ∈ S w := ⟨_,h,rfl⟩

theorem Change.valid (h : Change w l k) : Complete w l ∧ Complete w k ∧
    l.length ≤ k.length + 2 ∧ k.length ≤ l.length + 2 := by
  induction h with
  | block a b s hp hq =>
    refine ⟨s.prepend a,s.prepend b,?_⟩
    simp only [List.length_append]
    omega
  | under m _ ih =>
    refine ⟨ih.1.cons m,ih.2.1.cons m,?_⟩
    simp only [List.length_cons]
    omega

theorem Chain.cons (h : Chain u l k) (m : Move w i u) : Chain w (i :: l) (i :: k) := by
  induction h with
  | refl h => exact .refl (h.cons m)
  | single h => exact .single (.under m h)
  | trans _ _ a b => exact .trans a b

/-- Normal forms agree and any two normalizing scripts are connected. -/
theorem coherence (a : Walk w l u) (e : Terminal u) (b : Walk w k v) (f : Terminal v) :
    u = v ∧ Chain w l k := by
  induction w using termination.induction generalizing l k u v with
  | h w ih =>
    cases a with
    | nil =>
      cases b with
      | nil => exact ⟨rfl,.refl ⟨_,.nil _,e⟩⟩
      | cons m _ => exact (e m).elim
    | @cons _ x _ i p m a =>
      cases b with
      | nil => exact (f m).elim
      | @cons _ y _ j q n b =>
        obtain ⟨z,⟨r,g,gr⟩,⟨s,h,hs⟩⟩ := local_join m n
        obtain ⟨t,d,c,ed⟩ := completion z
        obtain ⟨eu,A⟩ := ih x ⟨i,m⟩ a e (g.append c) ed
        obtain ⟨ev,B⟩ := ih y ⟨j,n⟩ (h.append c) ed b f
        have mid := Change.block (.cons m g) (.cons n h) (t := t) ⟨d,c,ed⟩
          (by simp [gr]) (by simp [hs])
        exact ⟨eu.trans ev, (A.cons m).trans (.trans (.single mid) (B.cons n))⟩

theorem connected (a : Complete w l) (b : Complete w k) : Chain w l k := by
  obtain ⟨_,h,e⟩ := a
  obtain ⟨_,g,f⟩ := b
  exact (coherence h e g f).2

theorem Chain.barrier (h : Chain w l k) {a b : ℕ} (far : a + 2 < b)
    (empty : ∀ n ∈ S w, a < n → n < b → False) (hl : l.length ≤ a) : k.length ≤ a := by
  induction h with
  | refl => exact hl
  | single h =>
    have v := h.valid
    by_contra! hn
    exact empty _ v.2.1.mem hn (by omega)
  | trans _ _ ih jh => exact jh (ih hl)

/-- Consecutive attainable lengths differ by at most two. -/
theorem gaps {a b : ℕ} (ha : a ∈ S w) (hb : b ∈ S w)
    (empty : ∀ n ∈ S w, a < n → n < b → False) : b ≤ a + 2 := by
  obtain ⟨l,h,rfl⟩ := ha
  obtain ⟨k,g,rfl⟩ := hb
  by_contra! far
  have := (connected h g).barrier far empty le_rfl
  omega

end Ordered
