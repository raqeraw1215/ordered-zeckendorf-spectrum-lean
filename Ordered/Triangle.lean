import Ordered.Game

/-!
# The triangular component
`tab f n` lists the first n entries of a function. This lets the proof
locate each possible redex by a calculation on two adjacent slots.
-/
namespace Ordered

def tab (f : ℕ → ℕ) : ℕ → Word
  | 0 => []
  | n+1 => f 0 :: tab (fun k => f (k+1)) n

variable {n p m i j a b : ℕ} {f g : ℕ → ℕ} {u v : Word}

theorem tab_congr (h : ∀ k, f k = g k) (n) : tab f n = tab g n := by
  rw [funext h]

theorem tab_get (h : tab f n = tab g n) (hp : p < n) : f p = g p := by
  induction p generalizing n f g with
  | zero =>
    cases n with
    | zero => omega
    | succ n => exact (List.cons.inj h).1
  | succ p ih =>
    cases n with
    | zero => omega
    | succ n =>
      exact ih (f := fun k => f (k+1)) (g := fun k => g (k+1))
        (n := n) (List.cons.inj h).2 (by omega)

theorem tab_index (h : Move (tab f n) p v) : p+1 < n ∧ f (p+1) ≤ f p + 1 := by
  induction n generalizing f p v with
  | zero => cases h
  | succ n ih =>
    rw [tab] at h
    cases n with
    | zero => simp only [tab] at h; cases h with | next _ h => cases h
    | succ n =>
      rw [tab] at h
      cases h with
      | here r => exact ⟨by omega,r.eligible⟩
      | next _ h =>
        obtain ⟨hp,e⟩ := ih (f := fun k => f (k+1)) h
        exact ⟨by omega,e⟩

theorem tab_pair (hp : p+1 < n) (h : Rule (f p) (f (p+1)) [g p,g (p+1)])
    (same : ∀ k, k ≠ p → k ≠ p+1 → f k = g k) :
    Move (tab f n) p (tab g n) := by
  induction p generalizing n f g with
  | zero =>
    obtain _|_|n := n
    · omega
    · omega
    rw [tab, tab, tab, tab]
    have e := tab_congr (f := fun k => f (k+1+1)) (g := fun k => g (k+1+1))
      (fun k => same _ (by omega) (by omega)) n
    rw [e]
    exact .here h
  | succ p ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [tab,tab,same 0 (by omega) (by omega)]
      exact .next _ (ih (f := fun k => f (k+1)) (g := fun k => g (k+1)) (by omega)
        h (fun k a b => same _ (by omega) (by omega)))

theorem tab_merge (hp : p < n) (h : Rule (f p) (f (p+1)) [g p])
    (before : ∀ k, k < p → f k = g k) (after : ∀ k, p < k → f (k+1) = g k) :
    Move (tab f (n+1)) p (tab g n) := by
  induction p generalizing n f g with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [tab,tab,tab]
      have e := tab_congr (f := fun k => f (k+1+1)) (g := fun k => g (k+1))
        (fun k => after _ (by omega)) n
      rw [e]
      exact .here h
  | succ p ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [tab,tab,before 0 (by omega)]
      exact .next _ (ih (f := fun k => f (k+1)) (g := fun k => g (k+1)) (by omega) h
        (fun k a => before _ (by omega)) (fun k a => after _ (by omega)))

/-- Slot k of (i,j), with all three indices of the array starting at zero.
The five cases give E_(k+1), E_i, O_k, O_j and E_k in storage notation. -/
def slot (i j k : ℕ) : ℕ :=
  if k < i then 2*k+1 else if k = i then 2*i-1 else
  if k ≤ j then 2*k else if k = j+1 then 2*j else 2*k-1

def state (m i j : ℕ) : Word := tab (slot i j) (m+2)

def initial (m : ℕ) : Word :=
  tab (fun k => if k < m then 2*k+1 else if k = m then 2*m-1 else 2*m) (m+2)

def finish (m : ℕ) : Word := tab (fun k => 2*k+1) (m+1)

theorem start (m) : initial m = state m m m := by
  unfold initial state
  have e : ∀ n f g, (∀ k, k < n → f k = g k) → tab f n = tab g n := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro f g h
      rw [tab, tab, h 0 (by omega)]
      congr 1
      exact ih (fun k => f (k+1)) (fun k => g (k+1)) (fun k hk => h (k+1) (by omega))
  apply e
  intro k hk
  dsimp only [slot]
  split_ifs <;> omega

theorem state_injective (ij : i ≤ j) (jm : j ≤ m) (ab : a ≤ b) (bm : b ≤ m)
    (h : state m i j = state m a b) : i = a ∧ j = b := by
  have point : ∀ k, k < m+2 → slot i j k = slot a b k := fun _ hk => tab_get h hk
  have hi : i = a := by
    rcases lt_trichotomy i a with lt|eq|gt
    · have := point i (by omega)
      simp [slot,lt] at this
    · exact eq
    · have := point a (by omega)
      simp [slot,gt] at this
      omega
  subst a
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy j b with lt|eq|gt
  · have := point (j+1) (by omega)
    unfold slot at this
    split_ifs at this <;> omega
  · exact eq
  · have := point (b+1) (by omega)
    unfold slot at this
    split_ifs at this <;> omega

theorem finish_terminal (m) : Terminal (finish m) := by
  intro p v h
  have g := (tab_index h).2
  omega

theorem up_move (hi : 0 < i) (ij : i ≤ j) (jm : j ≤ m) :
    Move (state m i j) (i-1) (state m (i-1) j) := by
  apply tab_pair (by omega)
  · rw [show i-1+1 = i by omega]
    convert Rule.split (2*i-2) using 1 <;>
      simp [slot] <;> (try split_ifs) <;> omega
  · intro k h h'
    unfold slot
    split_ifs <;> omega

theorem down_move (ij : i < j) (jm : j ≤ m) :
    Move (state m i j) j (state m i (j-1)) := by
  apply tab_pair (by omega)
  · convert Rule.split (2*j-1) using 1 <;>
      simp [slot] <;> (try split_ifs) <;> omega
  · intro k h h'
    unfold slot
    split_ifs <;> omega

theorem final_move (im : i ≤ m) : Move (state m i i) i (finish m) := by
  apply tab_merge (by omega)
  · by_cases e : i = 0
    · subst i; exact .ones
    · convert Rule.merge (2*i-1) using 1 <;>
        simp [slot] <;> omega
  · intro k h
    simp [slot,h]
  · intro k h
    unfold slot
    split_ifs <;> omega

/-- The complete list of moves, including positions and successors. -/
theorem state_moves (ij : i ≤ j) (jm : j ≤ m) :
    Move (state m i j) p v ↔
      (0 < i ∧ p = i-1 ∧ v = state m (i-1) j) ∨
      (i < j ∧ p = j ∧ v = state m i (j-1)) ∨
      (i = j ∧ p = i ∧ v = finish m) := by
  constructor
  · intro h
    have g := (tab_index h).2
    have pos : (0 < i ∧ p = i-1) ∨ p = j := by
      unfold slot at g
      split_ifs at g <;> omega
    rcases pos with ⟨hi,rfl⟩ | rfl
    · exact .inl ⟨hi,rfl,h.unique (up_move hi ij jm)⟩
    · rcases ij.eq_or_lt with rfl|lt
      · exact .inr (.inr ⟨rfl,rfl,h.unique (final_move jm)⟩)
      · exact .inr (.inl ⟨lt,rfl,h.unique (down_move lt jm)⟩)
  · rintro (⟨hi,rfl,rfl⟩|⟨lt,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    · exact up_move hi ij jm
    · exact down_move lt jm
    · exact final_move jm

theorem state_live (ij : i ≤ j) (jm : j ≤ m) : ¬ Terminal (state m i j) := by
  intro t
  rcases ij.eq_or_lt with rfl|lt
  · exact t (final_move jm)
  · exact t (down_move lt jm)

theorem state_reachable (ij : i ≤ j) (jm : j ≤ m) :
    ∃ l, Walk (initial m) l (state m i j) := by
  have row : ∀ k ≤ m, ∃ l, Walk (initial m) l (state m k m) := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => rw [start]; exact ⟨[],.nil _⟩
    | of_succ k hk ih =>
      obtain ⟨l,h⟩ := ih
      exact ⟨_, h.append (.single (up_move (i := k+1) (by omega) hk le_rfl))⟩
  induction jm using Nat.decreasingInduction with
  | self => exact row i ij
  | of_succ j jm ih =>
    obtain ⟨l,h⟩ := ih (by omega)
    exact ⟨_, h.append (.single (down_move (j := j+1) (by omega) jm))⟩

theorem state_closed {l} (ij : i ≤ j) (jm : j ≤ m) (h : Walk (state m i j) l v) :
    v = finish m ∨ ∃ a b, a ≤ b ∧ b ≤ m ∧ v = state m a b := by
  induction l generalizing i j with
  | nil => cases h; exact .inr ⟨_,_,ij,jm,rfl⟩
  | cons p l ih =>
    cases h with
    | cons g t =>
      rcases (state_moves ij jm).mp g with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
      · exact ih (by omega) jm t
      · exact ih (by omega) (by omega) t
      · cases t with
        | nil => exact .inl rfl
        | cons g => exact (finish_terminal m g).elim

theorem component (m : ℕ) (v : Word) :
    (∃ l, Walk (initial m) l v) ↔
      v = finish m ∨ ∃ i j, i ≤ j ∧ j ≤ m ∧ v = state m i j := by
  constructor
  · rintro ⟨l,h⟩
    rw [start] at h
    exact state_closed le_rfl le_rfl h
  · rintro (rfl|⟨_,_,ij,jm,rfl⟩)
    · rw [start]
      exact ⟨_, .single (final_move le_rfl)⟩
    · exact state_reachable ij jm

end Ordered
