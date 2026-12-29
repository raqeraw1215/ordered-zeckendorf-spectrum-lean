import Ordered.Interval

/-!
# The case of at most one merge

Any reachable word has length at least the number of terminal terms.
In particular two simple triples are forbidden when at most one merge
remains. Switches can be forced to the front of a prefix whose length
is isolated among lengths to its (sorted) endpoint.
-/
namespace Ordered

variable {w u v z s t : Word} {i j x a b k n : ℕ} {p : Script}

def Thin (w : Word) : Prop := w.length ≤ Z (value w) + 1

theorem Move.le (m : Move w i v) : v.length ≤ w.length := m.stats.2.2.1

theorem Walk.le (h : Walk w p u) : u.length ≤ w.length := by
  induction h with
  | nil => exact le_rfl
  | cons m _ ih => exact ih.trans m.le

theorem Z_le (w : Word) : Z (value w) ≤ w.length := by
  obtain ⟨_,v,h,t⟩ := completion w
  rw [← h.stats.1,terminal_length t]
  exact h.le

theorem Thin.follow (h : Thin w) (g : Walk w p v) : Thin v := by
  unfold Thin at *
  rw [g.stats.1]
  exact g.le.trans h

theorem Thin.step (h : Thin w) (g : Move w i v) : Thin v := h.follow (.single g)

theorem Thin.bound (h : Thin w) (g : Walk w p v) : w.length ≤ v.length+1 := by
  have a := Z_le v
  rw [g.stats.1] at a
  exact h.trans (Nat.add_le_add_right a 1)

theorem Thin.tail (h : Thin (x :: w)) : Thin w := by
  obtain ⟨_,v,g,t⟩ := completion w
  have e := h.bound (g.left [x])
  simp at e
  unfold Thin
  rw [← g.stats.1, terminal_length t]
  omega

theorem Thin.no_rise (i : ℕ) (s : Word) : ¬ Thin (i :: (i+1) :: (i+1) :: s) := by
  intro h
  have f : Walk (i :: (i+1) :: (i+1) :: s) [0,0,0] ((i+3) :: s) :=
    .cons (.here (.merge i)) (.cons (.here (.swap (by omega))) (.single (.here (.merge (i+1)))))
  have := h.bound f
  simp at this

theorem Thin.no_fall (i : ℕ) (s : Word) : ¬ Thin ((i+1) :: (i+1) :: i :: s) := by
  intro h
  have f : Walk ((i+1) :: (i+1) :: i :: s) [1,1,0] ((i+3) :: s) :=
    .cons (.next _ (.here (.swap (by omega)))) (.cons (.next _ (.here (.merge i)))
      (.single (.here (.merge (i+1)))))
  have := h.bound f
  simp at this

inductive Switch : Word → Word → Prop
  | here {x y : ℕ} {s : Word} (h : y < x) : Switch (x :: y :: s) (y :: x :: s)
  | next (x) {w v} (h : Switch w v) : Switch (x :: w) (x :: v)

theorem Switch.move (h : Switch w v) : ∃ i, Move w i v := by
  induction h with
  | here h => exact ⟨_,.here (.swap h)⟩
  | next x _ ih =>
    obtain ⟨i,m⟩ := ih
    exact ⟨_,.next x m⟩

theorem Switch.len (h : Switch w v) : v.length = w.length := by
  induction h <;> simp_all

def Sorted (w : Word) : Prop := ∀ ⦃v⦄, ¬ Switch w v

theorem Sorted.tail (h : Sorted (a :: w)) : Sorted w := fun _ s => h (.next a s)

theorem Sorted.head_le (h : Sorted (a :: b :: w)) : a ≤ b := by
  by_contra! e
  exact h (.here e)

theorem Sorted.first (h : Sorted (a :: w)) : ∀ b ∈ w, a ≤ b := by
  induction w generalizing a with
  | nil => simp
  | cons x w ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact h.head_le
    · exact h.head_le.trans (ih h.tail _ hb)

/-- A comparison in which the continuation on the first side uses
only switches. The other side is an ordinary walk. -/
inductive Push : Word → Word → Prop
  | same (w) : Push w w
  | one {w v z p} (a : Switch w z) (g : Walk v p z)
      (h : 1 ≤ p.length ∧ p.length ≤ 2) : Push w v
  | two {w v z u p} (a : Switch w u) (b : Switch u z) (g : Walk v p z)
      (h : 1 ≤ p.length ∧ p.length ≤ 2) : Push w v

theorem Push.next (a) (f : Push u v) : Push (a :: u) (a :: v) := by
  cases f with
  | same => exact .same _
  | one h g e => exact .one (.next a h) (g.left [a]) (by simpa)
  | two h k g e => exact .two (.next a h) (.next a k) (g.left [a]) (by simpa)

theorem Push.pair (s : Switch u z) (m : Move v i z) : Push u v :=
  .one s (.single m) (by simp)

theorem Push.braid (h : b < a) (e : x < b) (t : Word) :
    Push (b :: a :: x :: t) (a :: x :: b :: t) :=
  .two (.next _ (.here (e.trans h))) (.here e)
    (.cons (.here (.swap (e.trans h))) (.single (.next _ (.here (.swap h))))) (by simp)

theorem Push.braid' (h : b < a) (e : x < b) (t : Word) :
    Push (a :: x :: b :: t) (b :: a :: x :: t) :=
  .two (.here (e.trans h)) (.next _ (.here h))
    (.cons (.next _ (.here (.swap (e.trans h)))) (.single (.here (.swap e)))) (by simp)

private theorem push_head (r : Rule a b s) (len : s.length = 2)
    (d : Thin (a :: b :: t)) (f : Switch (a :: b :: t) v) : Push (s ++ t) v := by
  cases f with
  | here h =>
    rw [r.unique (.swap h)]
    exact .same _
  | next _ f =>
    cases f with
    | @next _ _ v f =>
      have e : ∀ s : Word, Switch (s ++ t) (s ++ v) := by
        intro s
        induction s with
        | nil => exact f
        | cons a _ ih => exact .next a ih
      exact .pair (e s) (.here r)
    | @here _ c t h =>
      cases r with
      | ones => omega
      | merge => simp at len
      | swap g => exact .braid g h t
      | split i =>
        have low : c ≤ i-1 := by
          by_contra! g
          have he : c = i := by omega
          subst c
          exact Thin.no_fall _ _ d
        have e : Walk ((i+1) :: c :: (i+1) :: t) [0,1] (c :: (i-1) :: (i+2) :: t) :=
          .cons (.here (.swap h)) (.single (.next _ (.here (.split i))))
        rcases low.eq_or_lt with rfl|lt
        · exact .one (.next _ (.here (by omega))) e (by simp)
        · exact .two (.next _ (.here (by omega))) (.here lt) e (by simp)

private theorem push_before (h : b < a) (g : Move (b :: t) i u)
    (len : u.length = (b :: t).length) : Push (a :: u) (b :: a :: t) := by
  cases g with
  | next _ g => exact .pair (.here h) (.next _ (.next _ g))
  | @here _ c s t r =>
    cases r with
    | ones => simp at len
    | merge => simp at len
    | swap e => exact .braid' h e t
    | split i =>
      have e : Walk ((i+1) :: a :: (i+1) :: t) [1,0] ((i-1) :: (i+2) :: a :: t) :=
        .cons (.next _ (.here (.swap h))) (.single (.here (.split i)))
      by_cases eq : a = i+2
      · subst a
        exact .one (.here (by omega)) e (by simp)
      · exact .two (.here (by omega)) (.next _ (.here (by omega))) e (by simp)

theorem push_switch (m : Move w i u) (len : u.length = w.length)
    (d : Thin w) (f : Switch w v) : Push u v := by
  induction m generalizing v with
  | here h => exact push_head h (by simp only [List.length_append,List.length_cons] at len; omega) d f
  | next x m ih =>
    simp only [List.length_cons, Nat.add_left_inj] at len
    cases f with
    | here h => exact push_before h m len
    | next _ f => exact (ih len d.tail f).next x

/-- The path length n is attainable but neither adjacent length is, with
both endpoints fixed. This condition is inherited by every suffix. -/
structure Rigid (w y : Word) (n : ℕ) : Prop where
  path : ∃ p, Walk w p y ∧ p.length = n
  isolated : ∀ ⦃p⦄, Walk w p y → p.length ≤ n+1 → n ≤ p.length+1 → p.length = n

variable {y : Word}

theorem Rigid.suffix (h : Rigid w y n) (f : Walk w p u) (g : Walk u s y)
    (e : p.length + s.length = n) : Rigid u y s.length := by
  refine ⟨⟨_,g,rfl⟩,?_⟩
  intro k t a b
  have := h.isolated (f.append t) (by rw [List.length_append];omega)
    (by rw [List.length_append];omega)
  rw [List.length_append] at this
  omega

theorem Rigid.drop (h : Rigid w y n) (m : Move w i u)
    (f : Walk u p y) (e : p.length+1 = n) : Rigid u y p.length :=
  h.suffix (.single m) f (by simp;omega)

theorem Rigid.replace_head (h : Rigid w y n) (m : Move w i u)
    (f : Walk u p y) (a : p.length ≤ n) (b : n ≤ p.length+2) :
    ∃ k, n = k+1 ∧ Rigid u y k := by
  have e := h.isolated (.cons m f) (by rw [List.length_cons];omega)
    (by rw [List.length_cons];omega)
  rw [List.length_cons] at e
  exact ⟨_,e.symm,h.drop m f e⟩

/-- A rigid length-preserving prefix to a sorted word can begin with any
available switch. This does not assume that the other steps are switches. -/
theorem Rigid.force (h : Rigid w y n) (d : Thin w) (len : y.length = w.length)
    (sy : Sorted y) (s : Switch w v) : ∃ k, n = k+1 ∧ Rigid v y k := by
  induction n using Nat.strong_induction_on generalizing w v with
  | h n ih =>
    obtain ⟨p,f,e⟩ := h.path
    obtain ⟨i,m⟩ := s.move
    cases f with
    | nil => exact (sy s).elim
    | @cons _ u _ j q g t =>
      rw [List.length_cons] at e
      have lu : u.length = w.length := le_antisymm g.le (len ▸ t.le)
      have r := h.drop g t e
      have du := d.step g
      cases push_switch g lu d s with
      | same => exact ⟨_,e.symm,r⟩
      | one a b hlen =>
        obtain ⟨k,ek,fk⟩ := ih q.length (by omega) r du (len.trans lu.symm) a
        obtain ⟨p,hp,ep⟩ := fk.path
        exact h.replace_head m (b.append hp) (by rw [List.length_append];omega)
          (by rw [List.length_append];omega)
      | two a b c hlen =>
        obtain ⟨k,ek,fk⟩ := ih q.length (by omega) r du (len.trans lu.symm) a
        obtain ⟨_,am⟩ := a.move
        obtain ⟨l,el,fl⟩ := ih k (by omega) fk (du.step am)
          (len.trans (a.len.trans lu).symm) b
        obtain ⟨p,hp,ep⟩ := fl.path
        exact h.replace_head m (c.append hp) (by rw [List.length_append];omega)
          (by rw [List.length_append];omega)

end Ordered
