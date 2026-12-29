import Ordered.Rigid
import Ordered.Witness

/-! # A sharp bound on the total number of holes when at most one merge remains -/
namespace Ordered

variable {w u v z y s : Word} {i j n k : ℕ}

theorem Detour.size (d : Detour w i u v) : i+3 ≤ w.length ∧ v.length+1 = w.length := by
  induction d with
  | split => exact ⟨by simp,rfl⟩
  | swap => exact ⟨by simp,rfl⟩
  | next _ _ ih => simp only [List.length_cons]; omega

theorem Detour.recover (d : Detour w i u v) (e : Detour y i z v) : w = y := by
  induction d generalizing y z with
  | split => cases e; rfl
  | swap => cases e; rfl
  | next a _ ih =>
    cases e with
    | next _ e => rw [ih e]

theorem Detour.right (d : Detour w i u v) : Move w (i+1) v := by
  induction d with
  | split => exact .next _ (.here (.merge _))
  | swap => exact .next _ (.here (.merge _))
  | next x _ ih => exact .next x ih

theorem Terminal.sorted (t : Terminal w) : Sorted w := by
  intro v s
  obtain ⟨_,m⟩ := s.move
  exact t m

/-- At an isolated exception with one merge left, the switch case would
force a second merge. In the split case the direct branch is terminal. -/
theorem Detour.thin (d : Detour w i u v) (h : Thin w)
    (only : ∀ j z, Move w j z → j = i ∨ j = i+1) : Sorted w ∧ Terminal v := by
  induction d with
  | swap i s =>
    have f : Walk ((i+1) :: i :: (i+1) :: s) [1,0] ((i+3) :: s) :=
      .cons (.next _ (.here (.merge i))) (.single (.here (.merge (i+1))))
    have := h.bound f
    simp at this
  | split i s =>
    have tail : Terminal ((i+2) :: s) := by
      intro p z m
      have := only _ _ (.next _ (.next _ m))
      omega
    constructor
    · intro u a
      cases a with
      | here lt => omega
      | next _ a => cases a with
        | here lt => omega
        | next _ a => exact tail.sorted a
    · intro j z m
      have g : Move ((i+1) :: (i+1) :: (i+2) :: s) 1 ((i+1) :: (i+3) :: s) :=
        .next _ (.here (.merge (i+1)))
      have len := h.bound (.cons g (.single m))
      cases m with
      | here r => have := r.eligible; omega
      | next _ m =>
        cases m with
        | next _ m => exact tail (.next _ m)
        | here r =>
          have := terminal_gap tail
          cases r with
          | merge => simp at len
          | split => omega
          | swap => omega
  | @next a t p r s d ih =>
    have inert : ¬ ∃ v, Move (a :: t) 0 v := by
      rintro ⟨v,m⟩
      have := only _ _ m
      omega
    obtain ⟨st,tv⟩ := ih h.tail (fun j z m => by
      have := only _ _ (.next a m)
      omega)
    constructor
    · intro v m
      cases m with
      | here lt => exact inert ⟨_,.here (.swap lt)⟩
      | next _ m => exact st m
    · intro j v m
      cases m with
      | here f => cases d <;> exact inert ⟨_,.here f⟩
      | next _ m => exact tv m

def Anchor (w : Word) (n i : ℕ) : Prop :=
  ∃ y u v, Detour y i u v ∧ Terminal v ∧ Sorted y ∧
    y.length = w.length ∧ Rigid w y (n-2) ∧ 2 ≤ n

theorem anchor_exists (h : Thin w) (a : n ∈ holes w) : ∃ i, Anchor w n i := by
  obtain ⟨p,y,k,g,e,d⟩ := hole_witness a
  have lo := d.neighbors.1
  have hi := d.neighbors.2.2
  obtain ⟨i,u,v,_,m,b,only,_,single⟩ := d
  obtain ⟨sy,t⟩ := b.thin (h.follow g) (fun j z f => (only j z f).imp And.left And.left)
  have eq : 0+1 = k := single 0 ⟨[],⟨_,.nil _,t⟩,rfl⟩
  have l := h.bound (g.append (.single m))
  have size := b.size
  have len := g.le
  refine ⟨i,y,u,v,b,t,sy,by omega,?_,by omega⟩
  refine ⟨⟨p,g,by omega⟩,?_⟩
  intro q f le ge
  by_contra ne
  apply a.1
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [show n = q.length + (k+2) by omega]
    exact f.shift hi
  · rw [show n = q.length + k by omega]
    exact f.shift lo

theorem Anchor.unique (h : Thin w) (a : Anchor w n i) (b : Anchor w k i) : n = k := by
  obtain ⟨y,u,v,d,t,s,l,r,e⟩ := a
  obtain ⟨y',u',v',d',t',_,_,r',e'⟩ := b
  obtain ⟨_,p,_⟩ := r.path
  obtain ⟨_,q,_⟩ := r'.path
  obtain rfl := (coherence (p.append (.single d.right)) t (q.append (.single d'.right)) t').1
  obtain rfl := d.recover d'
  have := rigid_unique h l s r r'
  omega

/-- Includes every game with no merge and every game with exactly one
merge, irrespective of word size, index size or the order of the letters. -/
theorem one_merge_bound (h : w.length ≤ Z (value w) + 1) :
    (holes w).ncard ≤ w.length - 2 := by
  classical
  let f : ℕ → ℕ := fun n => if e : n ∈ holes w then (anchor_exists h e).choose else 0
  have good : ∀ n ∈ holes w, Anchor w n (f n) := by
    intro n e
    simpa only [f,dif_pos e] using (anchor_exists h e).choose_spec
  let r := Finset.range (w.length-2)
  have mem : ∀ n ∈ holes w, f n ∈ (r : Set ℕ) := by
    intro n e
    obtain ⟨_,_,_,d,_,_,l,_⟩ := good n e
    apply Finset.mem_range.mpr
    have := d.size
    omega
  have inj : Set.InjOn f (holes w) := by
    intro n a k b e
    have g := good n a
    rw [e] at g
    exact g.unique h (good k b)
  simpa only [r,Set.ncard_coe_finset,Finset.card_range] using Set.ncard_le_ncard_of_injOn f mem inj (Finset.finite_toSet _)

theorem no_merge_interval (h : w.length ≤ Z (value w)) : holes w = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro n a
  obtain ⟨i,_,_,_,d,t,_,l,r,_⟩ := anchor_exists (le_trans h (Nat.le_succ _)) a
  obtain ⟨_,p,_⟩ := r.path
  have f := terminal_length t
  rw [d.right.stats.1,p.stats.1] at f
  have := d.size
  omega

theorem tab_length (f : ℕ → ℕ) (n : ℕ) : (tab f n).length = n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [tab,List.length_cons,ih]

theorem equality_family (m : ℕ) :
    (initial m).length = Z (value (initial m)) + 1 ∧
    (holes (initial m)).ncard = (initial m).length - 2 := by
  have h := terminal_length (finish_terminal m)
  rw [(final_move (le_refl m)).stats.1,← start] at h
  rw [holes_count,h]
  unfold initial finish
  rw [tab_length,tab_length]
  omega

end Ordered
