import Ordered.Thin

/-! # A length-preserving subsystem for the one-merge case

All switches are allowed. A split at letter j is allowed if every earlier
letter is strictly smaller than j and every later letter is at least j.
In a sorted word this picks the first pair of each repeated positive letter.
The system has equal-length joins and thus unique lengths to fixed endpoints.
-/
namespace Ordered

abbrev Tag := Option ℕ

def Before (a : ℕ) : Tag → Prop
  | none => True
  | some b => a < b

inductive Prefer : Tag → Word → Word → Prop
  | swap {a b : ℕ} {s : Word} (h : b < a) :
      Prefer none (a :: b :: s) (b :: a :: s)
  | split {i : ℕ} {s : Word} (e : ∀ a ∈ s, i+1 ≤ a) :
      Prefer (some (i+1)) ((i+1) :: (i+1) :: s) ((i-1) :: (i+2) :: s)
  | next {a j w v} (e : Before a j) (h : Prefer j w v) :
      Prefer j (a :: w) (a :: v)

inductive Run : Word → ℕ → Word → Prop
  | nil (w) : Run w 0 w
  | cons {w v z n j} (m : Prefer j w v) (r : Run v n z) : Run w (n+1) z

variable {a b c i j n k : ℕ} {r s t u v w z : Word} {x y : Tag}

theorem Before.none (a : ℕ) : Before a Option.none := trivial

theorem Prefer.move (f : Prefer x w v) : ∃ i, Move w i v := by
  induction f with
  | swap h => exact ⟨_,.here (.swap h)⟩
  | split _ => exact ⟨_,.here (.split _)⟩
  | next _ _ ih =>
    obtain ⟨_,m⟩ := ih
    exact ⟨_,.next _ m⟩

theorem Prefer.decrease (f : Prefer x w v) : phi v < phi w := by
  obtain ⟨_,m⟩ := f.move
  exact m.decrease

theorem Switch.prefer (h : Switch w u) : Prefer none w u := by
  induction h with
  | here h => exact .swap h
  | next _ _ ih => exact .next trivial ih

theorem Prefer.switch (h : Prefer none w u) : Switch w u := by
  induction w generalizing u with
  | nil => cases h
  | cons a w ih =>
    cases h with
    | swap h => exact .here h
    | next _ h => exact .next a (ih h)

private theorem bounded (m : Prefer x w v) (bound : ∀ b ∈ w, a ≤ b)
    (hb : Before a x) (d : Thin (a :: w)) :
    (∀ b ∈ v, a ≤ b) ∧ Before (a+1) x := by
  induction m generalizing a with
  | swap h =>
    simp only [List.forall_mem_cons] at bound ⊢
    exact ⟨⟨bound.2.1,bound.1,bound.2.2⟩,trivial⟩
  | @split i s h =>
    change a < i+1 at hb
    have ne : a ≠ i := by rintro rfl; exact Thin.no_rise _ _ d
    simp only [List.forall_mem_cons, Before] at bound ⊢
    exact ⟨⟨by omega,by omega,bound.2.2⟩,by omega⟩
  | @next b j w v eb f ih =>
    simp only [List.forall_mem_cons] at bound ⊢
    by_cases e : a = b
    · subst a
      obtain ⟨h,g⟩ := ih bound.2 eb d.tail
      exact ⟨⟨le_rfl,h⟩,g⟩
    · cases j with
      | none =>
        have aux : ∀ a, (∀ b ∈ w, a ≤ b) → ∀ b ∈ v, a ≤ b := by
          have g := f.switch
          clear ih f d eb hb bound
          induction g with
          | here => simp [and_left_comm]
          | next _ _ ih =>
            intro i h
            simp only [List.forall_mem_cons] at h ⊢
            exact ⟨h.1,ih _ h.2⟩
        exact ⟨⟨bound.1,aux _ bound.2⟩,trivial⟩
      | some k =>
        change b < k at eb
        have force : a+1 < k := by omega
        have aux : ∀ {w v : Word}, Prefer (some k) w v → (∀ x ∈ w, a ≤ x) →
            ∀ x ∈ v, a ≤ x := by
          intro w v h
          induction w generalizing v with
          | nil => cases h
          | cons x w ih =>
            intro e
            cases h with
            | split g =>
              simp only [List.forall_mem_cons] at e ⊢
              exact ⟨by omega,by omega,e.2.2⟩
            | next _ h =>
              simp only [List.forall_mem_cons] at e ⊢
              exact ⟨e.1,ih h e.2⟩
        exact ⟨⟨bound.1,aux f bound.2⟩,force⟩

private theorem across_split (e : ∀ a ∈ s, i+1 ≤ a) (d : Thin ((i+1) :: (i+1) :: s))
    (m : Prefer y ((i+1) :: (i+1) :: s) v) :
    v = (i-1) :: (i+2) :: s ∨
    ∃ z, Prefer y ((i-1) :: (i+2) :: s) z ∧ Prefer (some (i+1)) v z := by
  cases m with
  | swap h => omega
  | split => exact .inl rfl
  | next a h =>
    cases h with
    | swap h =>
      have := e _ List.mem_cons_self
      omega
    | split => simp [Before] at a
    | next b f =>
      obtain ⟨g,k⟩ := bounded f e b d.tail
      have l : Before (i-1) y := by
        cases y <;> simp [Before] at a ⊢
        omega
      exact .inr ⟨_,.next l (.next k f),.split g⟩

private theorem split_square (d : Thin w) (h : Prefer (some i) w u) (f : Prefer y w v) :
    u = v ∨ ∃ z, Prefer y u z ∧ Prefer (some i) v z := by
  induction w generalizing i u y v with
  | nil => cases h
  | cons a w ih =>
    cases h with
    | split e =>
      rcases across_split e d f with eq|t
      · exact .inl eq.symm
      · exact .inr t
    | next e h =>
      cases f with
      | swap lt =>
        change a < i at e
        cases h with
        | split => omega
        | next eb h => exact .inr ⟨_,.swap lt,.next eb (.next e h)⟩
      | split g =>
        rcases across_split g d (.next e h) with eq|⟨z,r,s⟩
        · exact .inl eq
        · exact .inr ⟨z,s,r⟩
      | next b f =>
        rcases ih d.tail h f with rfl|⟨z,r,s⟩
        · exact .inl rfl
        · exact .inr ⟨_,.next b r,.next e s⟩

theorem Run.single (h : Prefer x w v) : Run w 1 v := .cons h (.nil _)

theorem Run.append (h : Run w n u) (g : Run u k v) : Run w (k+n) v := by
  induction h with
  | nil => exact g
  | cons m _ ih => exact .cons m (ih g)

private theorem swap_square (h : Switch w u) (g : Switch w v) :
    ∃ z k, Run u k z ∧ Run v k z := by
  suffices aux : ∀ {s t r}, Switch s t → Switch s r → t = r ∨
      (∃ z, Switch t z ∧ Switch r z) ∨
      (∃ x y z, Switch t x ∧ Switch r y ∧ Switch x z ∧ Switch y z) by
    rcases aux h g with rfl|⟨z,a,b⟩|⟨x,y,z,a,b,c,e⟩
    · exact ⟨_,_,.nil _,.nil _⟩
    · exact ⟨_,_,.single a.prefer,.single b.prefer⟩
    · exact ⟨_,_,.cons a.prefer (.single c.prefer),.cons b.prefer (.single e.prefer)⟩
  intro s t r a b
  induction a generalizing r with
  | here lt =>
    cases b with
    | here => exact .inl rfl
    | next _ b =>
      cases b with
      | next _ b => exact .inr (.inl ⟨_,.next _ (.next _ b),.here lt⟩)
      | here h => exact .inr (.inr ⟨_,_,_,.next _ (.here (h.trans lt)),.here (h.trans lt),
          .here h,.next _ (.here lt)⟩)
  | next x a ih =>
    cases b with
    | here lt =>
      cases a with
      | next _ a => exact .inr (.inl ⟨_,.here lt,.next _ (.next _ a)⟩)
      | here h => exact .inr (.inr ⟨_,_,_,.here (h.trans lt),.next _ (.here (h.trans lt)),
          .next _ (.here lt),.here h⟩)
    | next _ b =>
      rcases ih b with rfl|⟨_,c,e⟩|⟨_,_,_,c,e,f,g⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨_,.next _ c,.next _ e⟩)
      · exact .inr (.inr ⟨_,_,_,.next _ c,.next _ e,.next _ f,.next _ g⟩)

theorem prefer_join (d : Thin w) (h : Prefer x w u) (f : Prefer y w v) :
    ∃ z k, Run u k z ∧ Run v k z := by
  cases x with
  | some x =>
    rcases split_square d h f with rfl|⟨_,a,b⟩
    · exact ⟨_,_,.nil _,.nil _⟩
    · exact ⟨_,_,.single a,.single b⟩
  | none =>
    cases y with
    | none => exact swap_square h.switch f.switch
    | some y =>
      rcases split_square d f h with rfl|⟨_,a,b⟩
      · exact ⟨_,_,.nil _,.nil _⟩
      · exact ⟨_,_,.single b,.single a⟩

def Stable (w : Word) : Prop := ∀ ⦃j v⦄, ¬ Prefer j w v

theorem stabilize (w : Word) : ∃ v n, Run w n v ∧ Stable v := by
  induction w using termination.induction with
  | h w ih =>
    by_cases e : Stable w
    · exact ⟨w,0,.nil _,e⟩
    · unfold Stable at e
      push_neg at e
      obtain ⟨j,v,p⟩ := e
      obtain ⟨z,n,g,f⟩ := ih v p.move
      exact ⟨_,_,.cons p g,f⟩

theorem stable_length (d : Thin w) (g : Run w n u) (a : Stable u)
    (h : Run w k v) (b : Stable v) : n = k := by
  induction w using termination.induction generalizing n u k v with
  | h w ih =>
    cases g with
    | nil => cases h with
      | nil => rfl
      | cons f => exact (a f).elim
    | cons e g =>
      cases h with
      | nil => exact (b e).elim
      | cons f h =>
        obtain ⟨z,_,p,q⟩ := prefer_join d e f
        obtain ⟨_,_,r,t⟩ := stabilize z
        have A := ih _ e.move (d.step e.move.choose_spec) g a (p.append r) t
        have B := ih _ f.move (d.step f.move.choose_spec) h b (q.append r) t
        omega

theorem run_length (d : Thin w) (g : Run w n u) (h : Run w k u) : n = k := by
  obtain ⟨v,l,t,e⟩ := stabilize u
  have := stable_length d (g.append t) e (h.append t) e
  omega

end Ordered
