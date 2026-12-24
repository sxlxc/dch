module

public import DCH.Merger.SearchSpineTrack
public import DCH.Merger.SearchSpineTidy
public import DCH.Merger.SearchSpineCrop
public import DCH.Merger.SearchSpineExecute
public import DCH.Merger.SearchSpineSplit
import Mathlib.Tactic

/-! Track both ends of a publication. The same two signals
delimit the removed cells and the replacement cells. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open Links
variable {d e l r : Point} {α β : Signal} {k : Cut}
  {g : Store} {dir rev : Bool} {at_ : ℝ} {ptr : Ref}

structure Stretch (k : Cut) (a b l r : Point) (α β : Signal) : Prop where
  front : Line a l k.front
  back : Line r b k.back
  old : Line l r k.old
  fresh : Line l r k.fresh
  wide : l.1<r.1
  first : Track α β k.old
  second : Track α β k.fresh
  tidy : ∀x∈k.after,Tidy x

theorem Near.le (h : Near xs dir d e) (line : Line a b xs) : d.1≤e.1 := by
  cases h with
  | same => exact le_rfl
  | shield one two meet =>
    exact (line.bounds one).2.1.le.trans
      ((congrArg Prod.fst meet).trans_le (line.bounds two).2.1.le)

theorem Window.stretch {p q : Signal}
    (window : Window a b d e dir rev k) (width : d.1<e.1)
    (before : Track p q k.before) (after : Track p q k.after)
    (res : Line a b k.after) (tidy : ∀x∈k.after,Tidy x) :
    ∃l r α β,Stretch k a b l r α β ∧ Near k.before dir l d ∧ Near k.before rev e r := by
  obtain ⟨⟨l,r,front,old,back,left,right⟩⟩ := window
  obtain ⟨α,h,m⟩ := Track.split before
  obtain ⟨β,first,t⟩ := m.split
  obtain ⟨α',h',m'⟩ := Track.split after
  obtain ⟨β',second,t'⟩ := m'.split
  obtain ⟨l',front',rest⟩ := Line.split res
  obtain ⟨r',fresh,back'⟩ := rest.split
  cases front.ends front'
  cases back.starts back'
  cases h.ends h'
  cases t.starts t'
  have line := front.append (old.append back)
  have wide := (left.le line).trans_lt (width.trans_le (right.le line))
  exact ⟨_,_,_,_,⟨front,back,old,fresh,wide,first,second,tidy⟩,left,right⟩

theorem Stretch.before (s : Stretch k a b l r α β) : Line a b k.before :=
  s.front.append (s.old.append s.back)

theorem Stretch.after (s : Stretch k a b l r α β) : Line a b k.after :=
  s.front.append (s.fresh.append s.back)

theorem fresh_sub (k : Cut) : k.fresh⊆k.after :=
  fun _ m => List.mem_append_right _ (List.mem_append_left _ m)

theorem Stretch.elsewhere (s : Stretch k a b l r α β) (out : at_∉Icc l.1 r.1)
    (old : Position b k.before at_ ptr) : Position b k.after at_ ptr := by
  obtain ⟨x,m,h⟩ := old
  refine ⟨x,?_,h⟩
  simp only [Cut.before,List.mem_append] at m
  simp only [Cut.after,List.mem_append]
  rcases m with f|u|v
  · exact .inl f
  · exact (out (Hits.range ⟨x,u,h.1⟩ s.old)).elim
  · exact .inr (.inr v)

theorem leftmost (line : Line a b xs) (track : Track α β xs) (lt : a.1<b.1) :
    ∃x∈xs,x.1=a ∧ x.2.2.2.1=α := by
  cases line with
  | nil => exact (lt_irrefl _ lt).elim
  | cons x _ _ =>
    cases track
    exact ⟨x,List.mem_cons_self,rfl,rfl⟩

theorem rightmost (line : Line a b xs) (track : Track α β xs) (lt : a.1<b.1) :
    ∃x∈xs,x.2.1=b ∧ x.2.2.2.2=β := by
  induction line generalizing α with
  | nil => exact (lt_irrefl _ lt).elim
  | cons x _ tail ih =>
    cases track with
    | cons _ more =>
      rcases tail.increasing with eq|later
      · subst_vars
        have h := tail.empty
        rw [h] at more
        exact ⟨x,List.mem_cons_self,rfl,Track.ends (.nil _) more⟩
      · obtain ⟨y,m,eq⟩ := ih more later
        exact ⟨y,List.mem_cons_of_mem _ m,eq⟩

theorem Stretch.left_origin (s : Stretch k a b l r α β)
    (mem : x∈k.before) (low : x.1=l) : x.2.2.2.1=α := by
  obtain ⟨y,m,first,eq⟩ := leftmost s.old s.first s.wide
  have same := s.before.same_start mem
    (List.mem_append_right _ (List.mem_append_left _ m)) (low.trans first.symm)
  exact same.symm ▸ eq

theorem Stretch.right_origin (s : Stretch k a b l r α β)
    (mem : x∈k.before) (high : x.2.1=r) : x.2.2.2.2=β := by
  obtain ⟨y,m,last,eq⟩ := rightmost s.old s.first s.wide
  have same := s.before.same_end mem
    (List.mem_append_right _ (List.mem_append_left _ m)) (high.trans last.symm)
  exact same.symm ▸ eq

end Spine
end DCH.Merger.ReversePatch
