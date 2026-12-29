import Ordered.Priority

/-! # Rigid prefixes have unique length in the one-merge regime -/
namespace Ordered

variable {w u v z y : Word} {i j n k : ℕ}

/-- In a sorted word one may move a split one position to the left within
its run of equal letters. Both successors then take one switch to agree. -/
private theorem prefer_or_slide (h : Move w i u) (s : Sorted w)
    (len : u.length = w.length) : (∃ x, Prefer (some x) w u) ∨
    (∃ j v z, j < i ∧ Move w j v ∧ Switch u z ∧ Switch v z) := by
  induction h with
  | @here a b r t h =>
    cases h with
    | ones => simp at len
    | merge => simp at len
    | swap lt => exact (s (.here lt)).elim
    | split x => exact .inl ⟨_,.split s.tail.first⟩
  | next a m ih =>
    simp only [List.length_cons,Nat.add_left_inj] at len
    rcases ih s.tail len with ⟨x,g⟩|⟨j,v,z,lt,b,f,h⟩
    · by_cases e : a < x
      · exact .inl ⟨_,.next e g⟩
      cases g with
      | @split x t lt =>
        have := s.head_le
        have eq : a = x+1 := by omega
        subst a
        exact .inr ⟨0,_,_,by omega,.here (.split x),.here (by omega),
          .next _ (.here (by omega))⟩
      | next b f =>
        simp only [Before] at b
        have := s.head_le
        omega
    · exact .inr ⟨_,_,_,Nat.succ_lt_succ lt,.next a b,.next a f,.next a h⟩

private theorem rigid_first (h : Rigid w y (n+1)) (d : Thin w)
    (len : y.length = w.length) (sy : Sorted y) : ∃ t v, Prefer t w v ∧ Rigid v y n := by
  by_cases sw : Sorted w
  · let ok (i : ℕ) := ∃ u, Move w i u ∧ Rigid u y n
    have ex : ∃ i, ok i := by
      obtain ⟨p,g,e⟩ := h.path
      cases g with
      | nil => simp at e
      | cons f g =>
        rw [List.length_cons] at e
        refine ⟨_,_,f,?_⟩
        have a := h.drop f g e
        simpa only [Nat.succ.inj e] using a
    classical
    obtain ⟨u,f,hf⟩ := Nat.find_spec ex
    obtain ⟨p,g,e⟩ := hf.path
    have lu : u.length = w.length := le_antisymm f.le (len ▸ g.le)
    rcases prefer_or_slide f sw lu with ⟨x,b⟩|⟨j,v,z,lt,b,a,c⟩
    · exact ⟨_,_,b,hf⟩
    · obtain ⟨k,eq,r⟩ := hf.force (d.step f) (len.trans lu.symm) sy a
      obtain ⟨l,t,el⟩ := r.path
      obtain ⟨_,m⟩ := c.move
      have hv := h.drop b (.cons m t) (by rw [List.length_cons];omega)
      rw [List.length_cons,el,← eq] at hv
      exact (Nat.find_min ex lt ⟨v,b,hv⟩).elim
  · unfold Sorted at sw
    push_neg at sw
    obtain ⟨v,a⟩ := sw
    obtain ⟨k,e,r⟩ := h.force d len sy a
    exact ⟨_,_,a.prefer,by rwa [Nat.succ.inj e]⟩

theorem Rigid.run (h : Rigid w y n) (d : Thin w)
    (len : y.length = w.length) (sy : Sorted y) : Run w n y := by
  induction n generalizing w with
  | zero =>
    obtain ⟨p,g,e⟩ := h.path
    cases g with
    | nil => exact .nil _
    | cons => simp at e
  | succ n ih =>
    obtain ⟨t,v,m,r⟩ := rigid_first h d len sy
    obtain ⟨_,f⟩ := m.move
    obtain ⟨_,g,_⟩ := r.path
    exact .cons m (ih r (d.step f) (le_antisymm g.le (f.le.trans len.ge)))

theorem rigid_unique (d : Thin w) (len : y.length = w.length) (sy : Sorted y)
    (h : Rigid w y n) (g : Rigid w y k) : n = k :=
  run_length d (h.run d len sy) (g.run d len sy)

end Ordered
