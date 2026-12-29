import Ordered.Spectrum
import Ordered.Catalan

/-! # A local witness for every missing length

At the last state where a specified missing length still separates plays,
there are exactly two choices. The right successor has a singleton spectrum.
-/
namespace Ordered

variable {w u v : Word} {n i j : ℕ} {p : Script}

theorem Walk.shift (h : Walk w p v) (a : n ∈ S v) : p.length + n ∈ S w := by
  obtain ⟨l,g,rfl⟩ := a
  exact ⟨_,g.prepend h,List.length_append⟩

theorem Move.shift (h : Move w i v) (a : n ∈ S v) : n+1 ∈ S w := by
  obtain ⟨l,g,rfl⟩ := a
  exact ⟨_,g.cons h,rfl⟩

def Below (w : Word) (n : ℕ) : Prop := ∀ a ∈ S w, a < n
def Above (w : Word) (n : ℕ) : Prop := ∀ a ∈ S w, n < a

theorem separate (a : Move w i u) (b : Move w j v) (hu : Above u n) (hv : Below v n) :
    j = i+1 ∧ Detour w i u v := by
  rcases refined_join a b with ⟨z,l,k,f,g,_,_,e,_⟩|d|⟨_,d⟩
  · obtain ⟨t,h⟩ := spectrum_nonempty z
    have := hu _ (f.shift h)
    have := hv _ (g.shift h)
    omega
  · exact d
  · obtain ⟨l,f,_⟩ := d.walk
    obtain ⟨t,h⟩ := spectrum_nonempty u
    have := hu _ h
    have := hv _ (f.shift h)
    omega

/-- A fork whose two successors lie on opposite sides of n. -/
def Witness (w : Word) (n : ℕ) : Prop :=
  ∃ i u v, Move w i u ∧ Move w (i+1) v ∧ Detour w i u v ∧
    (∀ j z, Move w j z → (j = i ∧ z = u) ∨ (j = i+1 ∧ z = v)) ∧
    Above u n ∧ (∀ a ∈ S v, a+1 = n)

private theorem both_first (h : n+1 ∈ holes w) :
    (∃ i u a, Move w i u ∧ a ∈ S u ∧ n < a) ∧
    (∃ j v b, Move w j v ∧ b ∈ S v ∧ b < n) := by
  obtain ⟨_,⟨b,⟨k,⟨v,g,e⟩,rfl⟩,hb⟩,⟨a,⟨l,⟨u,f,d⟩,rfl⟩,ha⟩⟩ := h
  cases f with
  | nil => simp at ha
  | cons m f =>
    cases g with
    | nil => exact (e m).elim
    | cons r g =>
      rw [List.length_cons] at ha hb
      exact ⟨⟨_,_,_,m,⟨_,⟨_,f,d⟩,rfl⟩,by omega⟩,
             ⟨_,_,_,r,⟨_,⟨_,g,e⟩,rfl⟩,by omega⟩⟩

theorem last_fork (h : n+1 ∈ holes w) (stop : ∀ i v, Move w i v → n ∉ holes v) :
    Witness w n := by
  have side : ∀ i v, Move w i v → Above v n ∨ Below v n := by
    intro i v a
    by_cases high : Above v n
    · exact .inl high
    · unfold Above at high
      push_neg at high
      obtain ⟨b,hb,le⟩ := high
      have miss : n ∉ S v := fun t => h.1 (a.shift t)
      have lt := lt_of_le_of_ne le (by rintro rfl; contradiction)
      right
      intro k hk
      rcases lt_trichotomy k n with lt|eq|gt
      · exact lt
      · subst k; contradiction
      · exact (stop i v a ⟨miss,⟨_,hb,lt⟩,⟨_,hk,gt⟩⟩).elim
  obtain ⟨⟨i,u,x,a,hx,gt⟩,⟨j,v,y,b,hy,lt⟩⟩ := both_first h
  have hu := (side i u a).resolve_right (fun low => (not_lt_of_ge gt.le) (low _ hx))
  have hv := (side j v b).resolve_left (fun high => (not_lt_of_ge lt.le) (high _ hy))
  obtain ⟨rfl,d⟩ := separate a b hu hv
  refine ⟨i,u,v,a,b,d,?_,hu,?_⟩
  · intro j z c
    rcases side j z c with H|L
    · have eq := (separate c b H hv).1
      have : j = i := by omega
      subst j
      exact .inl ⟨rfl,c.unique a⟩
    · obtain ⟨rfl,_⟩ := separate a c hu L
      exact .inr ⟨rfl,c.unique b⟩
  · intro k hk
    obtain ⟨l,t,e⟩ := d.walk
    have := hu _ (t.shift hk)
    have := hv _ hk
    omega

/-- Every hole has a legal prefix to one of the two isolated forks.
The residual hole at the fork is n+1. -/
theorem hole_witness (h : i ∈ holes w) :
    ∃ p v n, Walk w p v ∧ i = p.length + (n+1) ∧ Witness v n := by
  induction i generalizing w with
  | zero => obtain ⟨a,_,lt⟩ := h.2.1; omega
  | succ i ih =>
    by_cases stop : ∀ j v, Move w j v → i ∉ holes v
    · exact ⟨[],w,i,.nil _,by simp,last_fork h stop⟩
    · push_neg at stop
      obtain ⟨j,v,m,k⟩ := stop
      obtain ⟨p,z,n,g,e,d⟩ := ih k
      exact ⟨_,_,_,.cons m g,by rw [List.length_cons]; omega,d⟩

theorem Witness.neighbors (h : Witness w n) :
    n ∈ S w ∧ n+1 ∉ S w ∧ n+2 ∈ S w := by
  obtain ⟨i,u,v,a,b,d,all,hu,hv⟩ := h
  obtain ⟨k,g⟩ := spectrum_nonempty v
  have e := hv _ g
  refine ⟨e ▸ b.shift g,?_,?_⟩
  · rintro ⟨l,⟨z,f,t⟩,eq⟩
    cases f with
    | nil => simp at eq
    | @cons _ s _ j p m f =>
      rw [List.length_cons] at eq
      have h : p.length ∈ S s := ⟨_,⟨_,f,t⟩,rfl⟩
      rcases all j s m with ⟨_,rfl⟩|⟨_,rfl⟩
      · have := hu _ h; omega
      · have := hv _ h; omega
  · obtain ⟨l,f,len⟩ := d.walk
    have := a.shift (f.shift g)
    rwa [show n+2 = l.length + k + 1 by omega]

end Ordered
