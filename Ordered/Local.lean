import Ordered.Game

/-! # A bounded joining diagram for each critical pair

The branches can be taken within one move of each other in length
except for the two families specified by `Detour`.
-/
namespace Ordered

def Short (u v : Word) : Prop := ∃ l : Script, Walk u l v ∧ l.length ≤ 2
def Join (u v : Word) : Prop := ∃ z, Short u z ∧ Short v z

variable {a b c i j : ℕ} {r s t u v w : Word}

theorem Rule.lower (i : ℕ) : Rule (i-1) i [i+1] := by
  cases i with
  | zero => exact .ones
  | succ i => exact .merge i

/-- A short join with a discrepancy of at most one. -/
def Close (u v : Word) : Prop :=
  ∃ z l k, Walk u l z ∧ Walk v k z ∧ l.length ≤ 2 ∧ k.length ≤ 2 ∧
    l.length ≤ k.length + 1 ∧ k.length ≤ l.length + 1

theorem Close.refl (w) : Close w w :=
  ⟨w,[],[],.nil _,.nil _,by decide⟩
theorem Close.one (h : Move u i v) : Close u v :=
  ⟨v,[i],[],.single h,.nil _,by simp⟩
theorem Close.pair (h : Move u i w) (g : Move v j w) : Close u v :=
  ⟨w,[i],[j],.single h,.single g,by simp⟩
theorem Close.two_one {k} (h : Move u i t) (f : Move t j w) (g : Move v k w) :
    Close u v := ⟨w,[i,j],[k],.cons h (.single f),.single g,by simp⟩
theorem Close.both {k l} (h : Move u i t) (f : Move t j w) (g : Move v k s)
    (e : Move s l w) : Close u v :=
  ⟨w,[i,j],[k,l],.cons h (.single f),.cons g (.single e),by simp⟩

theorem Close.symm (h : Close u v) : Close v u := by
  obtain ⟨z,l,k,f,g,a,b,c,d⟩ := h
  exact ⟨z,k,l,g,f,b,a,d,c⟩

theorem Close.cons (a) (h : Close u v) : Close (a :: u) (a :: v) := by
  obtain ⟨z,l,k,f,g,e⟩ := h
  exact ⟨a :: z,_,_,f.left [a],g.left [a],by simpa only [List.length_map]⟩

theorem Close.append (h : Close u v) (s : Word) : Close (u ++ s) (v ++ s) := by
  obtain ⟨z,l,k,f,g,e⟩ := h
  exact ⟨z ++ s,l,k,f.right s,g.right s,e⟩

/-- The left choice reaches the right successor in two additional moves.
The right choice is always a merge of consecutive indices. -/
inductive Detour : Word → ℕ → Word → Word → Prop
  | split (i : ℕ) (s : Word) : Detour
      ((i+1) :: (i+1) :: (i+2) :: s) 0
      ((i-1) :: (i+2) :: (i+2) :: s) ((i+1) :: (i+3) :: s)
  | swap (i : ℕ) (s : Word) : Detour
      ((i+1) :: i :: (i+1) :: s) 0
      (i :: (i+1) :: (i+1) :: s) ((i+1) :: (i+2) :: s)
  | next (x : ℕ) {w p u v} (h : Detour w p u v) : Detour (x :: w) (p+1) (x :: u) (x :: v)

theorem Detour.walk (h : Detour w i u v) : ∃ l, Walk u l v ∧ l.length = 2 := by
  induction h with
  | split i s =>
    exact ⟨_,.cons (.next _ (.here (.split (i+1)))) (.single (.here (.lower i))),rfl⟩
  | swap i s =>
    exact ⟨_,.cons (.here (.merge i)) (.single (.here (.swap (by omega)))),rfl⟩
  | next x _ ih =>
    obtain ⟨l,g,e⟩ := ih
    exact ⟨_,g.left [x],by simpa⟩

theorem Detour.append (h : Detour w i u v) (s) : Detour (w ++ s) i (u ++ s) (v ++ s) := by
  induction h with
  | split => exact .split _ _
  | swap => exact .swap _ _
  | next x _ ih => exact .next x ih

theorem Detour.join (h : Detour w i u v) : Join u v := by
  obtain ⟨l,g,e⟩ := h.walk
  exact ⟨v,⟨_,g,e.le⟩,⟨[],.nil _,by decide⟩⟩

private theorem merge_swap (h : c < a+1) : Close [a+2,c] [a,c,a+1] := by
  by_cases he : c = a
  · subst c
    exact .pair (.here (.swap (by omega))) (.next _ (.here (.merge a)))
  · exact .symm (.two_one (.here (.swap (by omega))) (.next _ (.here (.merge a)))
      (.here (.swap (by omega))))

private theorem merge_split (a) : Close [a+2,a+1] [a,a-1,a+2] := by
  cases a with
  | zero => exact .pair (.here (.swap (by decide))) (.here .ones)
  | succ a =>
    exact .symm (.two_one (.here (.swap (by omega))) (.here (.merge a))
      (.here (.swap (by omega))))

private theorem split_swap (h : c < i+1) : Close [i-1,i+2,c] [i+1,c,i+1] := by
  rcases lt_trichotomy c (i-1) with lt | eq | gt
  · exact .both (.next _ (.here (.swap (by omega)))) (.here (.swap lt))
      (.here (.swap h)) (.next _ (.here (.split i)))
  · subst c
    exact .symm (.two_one (.here (.swap h)) (.next _ (.here (.split i)))
      (.next _ (.here (.swap (by omega)))))
  · have : c = i := by omega
    subst c
    exact .two_one (.next _ (.here (.swap (by omega)))) (.here (.lower i))
      (.next _ (.here (.merge i)))

private theorem swap_merge (h : b < a) :
    Close [b,a,b+1] [a,b+2] ∨ Detour [a,b,b+1] 0 [b,a,b+1] [a,b+2] := by
  by_cases ha : a = b+1
  · subst a; exact .inr (.swap b [])
  · left
    by_cases hb : a = b+2
    · subst a
      exact .two_one (.next _ (.here (.swap (by omega)))) (.next _ (.here (.merge (b+1))))
        (.here (.split (b+1)))
    · exact .two_one (.next _ (.here (.swap (by omega)))) (.here (.merge b))
        (.here (.swap (by omega)))

private theorem swap_equal (h : b < a) (g : Rule b b s) : Close [b,a,b] (a :: s) := by
  cases g with
  | ones =>
    by_cases ha : a = 1
    · subst a
      exact .two_one (.here (.merge 0)) (.here (.swap (by decide))) (.here (.split 0))
    · exact .two_one (.next _ (.here (.swap h))) (.here .ones) (.here (.swap (by omega)))
  | split i =>
    by_cases ha : a = i+2
    · subst a
      exact .two_one (.next _ (.here (.swap h))) (.here (.split i)) (.here (.swap (by omega)))
    · exact .both (.next _ (.here (.swap h))) (.here (.split i))
        (.here (.swap (by omega))) (.next _ (.here (.swap (by omega))))
  | swap h => omega

/-- A symbolic classification, with no bound on any letter. -/
theorem critical (h : Rule a b r) (g : Rule b c s) :
    Close (r ++ [c]) (a :: s) ∨ Detour [a,b,c] 0 (r ++ [c]) (a :: s) := by
  cases h with
  | ones =>
    cases g with
    | ones => exact .inl (.one (.here (.swap (by decide))))
    | merge => exact .inl (.one (.here (.split 0)))
    | swap h => omega
  | merge =>
    cases g with
    | merge => exact .inl (.one (.here (.split (a+1))))
    | split => exact .inl (merge_split a)
    | swap h => exact .inl (merge_swap h)
  | split i =>
    cases g with
    | merge => exact .inr (.split i [])
    | split => exact .inl (.pair (.next _ (.here (.swap (by omega)))) (.here (.swap (by omega))))
    | swap h => exact .inl (split_swap h)
  | swap h =>
    cases g with
    | ones => exact .inl (swap_equal h .ones)
    | merge => exact swap_merge h
    | split i => exact .inl (swap_equal h (.split i))
    | swap g =>
      exact .inl (.both (.next _ (.here (.swap (lt_trans g h)))) (.here (.swap g))
        (.here (.swap (lt_trans g h))) (.next _ (.here (.swap h))))

private theorem head_join (h : Rule a b r) (g : Move (a :: b :: t) i v) :
    Close (r ++ t) v ∨ i = 1 ∧ Detour (a :: b :: t) 0 (r ++ t) v := by
  cases g with
  | here g => rw [h.unique g]; exact .inl (.refl _)
  | next _ g =>
    cases g with
    | @here _ c s tail g =>
      rcases critical h g with f | f
      · have e := f.append tail
        rw [List.append_assoc] at e
        exact .inl e
      · have e := f.append tail
        rw [List.append_assoc] at e
        exact .inr ⟨rfl,e⟩
    | next _ g => exact .inl (.pair (g.left r) (.here h))

theorem refined_join (h : Move w i u) (g : Move w j v) :
    Close u v ∨ (j = i+1 ∧ Detour w i u v) ∨ (i = j+1 ∧ Detour w j v u) := by
  induction h generalizing j v with
  | here h =>
    rcases head_join h g with f|f
    · exact .inl f
    · exact .inr (.inl f)
  | next x h ih =>
    cases g with
    | here g =>
      rcases head_join g (.next _ h) with f|f
      · exact .inl f.symm
      · exact .inr (.inr f)
    | next _ g =>
      rcases ih g with f|⟨e,f⟩|⟨e,f⟩
      · exact .inl (f.cons x)
      · exact .inr (.inl ⟨by omega,.next x f⟩)
      · exact .inr (.inr ⟨by omega,.next x f⟩)

/-- Each branch takes at most two more steps after its specified first move. -/
theorem local_join (h : Move w i u) (g : Move w j v) : Join u v := by
  rcases refined_join h g with ⟨z,l,k,f,g,A,B,_⟩|⟨_,d⟩|⟨_,d⟩
  · exact ⟨z,⟨_,f,A⟩,⟨_,g,B⟩⟩
  · exact d.join
  · obtain ⟨z,a,b⟩ := d.join
    exact ⟨z,b,a⟩

end Ordered
