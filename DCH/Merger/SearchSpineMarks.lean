module

public import DCH.Merger.SearchSpineCover
import Mathlib.Tactic

/-! The two guard fields of an interleaved slot are valid at both ends.
These statements include the first and last records of every reverse streak. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open ReverseWing Links
variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S}
  {p q r : SiteEnd T S K} {u w i j : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {g : Store}
local notation "End" => SiteEnd S T H

def Outgoing (xs : Tape) (a : End) :=
  ∃x∈xs, x.1=a.point ∧ x.2.2.2.1=signal a

def Incoming (xs : Tape) (a : End) :=
  ∃x∈xs, x.2.1=a.point ∧ x.2.2.2.2=signal a

theorem Outgoing.mono (m : Outgoing xs i) (sub : xs⊆ys) : Outgoing ys i := by
  obtain ⟨x,mem,ok⟩ := m
  exact ⟨x,sub mem,ok⟩

theorem Incoming.mono (m : Incoming xs i) (sub : xs⊆ys) : Incoming ys i := by
  obtain ⟨x,mem,ok⟩ := m
  exact ⟨x,sub mem,ok⟩

theorem held_marks (s : HeldSites tab p q) :
    p=q ∨ Outgoing ((tokens s).map ready) p ∧ Incoming ((tokens s).map ready) q := by
  induction s with
  | done => exact .inl rfl
  | @step a b c cell rest ih =>
    right
    let x := ready (a.point,b.point,token cell,signal a,signal b)
    change Outgoing (x::_) a ∧ Incoming (x::(tokens rest).map ready) c
    refine ⟨⟨x,List.mem_cons_self,rfl,rfl⟩,?_⟩
    rcases ih with eq|⟨_,tail⟩
    · subst c
      exact ⟨x,List.mem_cons_self,rfl,rfl⟩
    · exact tail.mono (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem reversed_marks {a b : EdgeEquality T S K} {e f : EdgeEquality S T H}
    (s : HeldSites tab (.equality a) (.equality b))
    (lo : a.point=e.point) (hi : b.point=f.point) (width : e.point.1<f.point.1) :
    Outgoing ((tokens s).map ready) (.equality e) ∧
    Incoming ((tokens s).map ready) (.equality f) := by
  rcases held_marks s with eq|⟨⟨x,mx,l,sx⟩,⟨y,my,h,sy⟩⟩
  · cases eq; exact (width.ne (congrArg Prod.fst (lo.symm.trans hi))).elim
  · change x.1=a.point at l
    change y.2.1=b.point at h
    refine ⟨⟨x,mx,l.trans lo,sx.trans ?_⟩,⟨y,my,h.trans hi,sy.trans ?_⟩⟩
    · simp only [signal,lo]
    · simp only [signal,hi]

def Marked (xs : Tape) (i j : End) := Outgoing xs i ∧ Incoming xs j

theorem extend_marks {list : List End}
    (one : Marked xs u i) (tail : (i::list).IsChain (Marked ys))
    (sub : ys⊆xs) : (u::i::list).IsChain (Marked xs) :=
  List.isChain_cons_cons.mpr ⟨one,tail.imp fun _ _ ok => ⟨ok.1.mono sub,ok.2.mono sub⟩⟩

theorem marks (s : Sites table u w) (other : Opposite (K:=K) tab s.bands) :
    (u::s.records).IsChain (Marked (s.slots++held other)) := by
  induction s with
  | done => exact List.isChain_singleton _
  | @step a b c cell tail ih =>
    cases cell with
    | forward a b arc data width =>
      cases other with
      | forward _ _ more =>
        let x : Slot := (a.point,b.point,numericToken arc.saved,signal a,signal b)
        refine extend_marks (ys:=tail.slots++held more)
          ⟨⟨x,List.mem_cons_self,rfl,rfl⟩,⟨x,List.mem_cons_self,rfl,rfl⟩⟩ (ih more) ?_
        exact fun _ m => List.mem_cons_of_mem x m
    | reverse e f width =>
      cases other with
      | reverse _ _ a b low high cells more =>
        obtain ⟨one,two⟩ := reversed_marks cells low high width
        simp only [Sites.records,Sites.slots,Cell.save,held,Opposite.blocks,flat_cons,List.map_append]
        have sub : (tokens cells).map ready⊆tail.slots++((tokens cells).map ready++held more) :=
          fun _ m => List.mem_append_right _ (List.mem_append_left _ m)
        refine extend_marks ⟨one.mono sub,two.mono sub⟩ (ih more) ?_
        intro x m
        rcases List.mem_append.mp m with left|right
        · exact List.mem_append_left _ left
        · exact List.mem_append_right _ (List.mem_append_right _ right)

theorem incident (chain : (u::ss.records).IsChain (Marked xs)) (here : i∈u::ss.records) :
    (i=w ∨ Outgoing xs i) ∧ (u=i ∨ Incoming xs i) := by
  induction ss with
  | done =>
    have eq := List.mem_singleton.mp here
    exact ⟨.inl eq,.inl eq.symm⟩
  | @step a b c cell tail ih =>
    obtain ⟨⟨first,second⟩,rest⟩ := List.isChain_cons_cons.mp chain
    rcases List.mem_cons.mp here with rfl|later
    · exact ⟨.inr first,.inl rfl⟩
    obtain ⟨out,front|prev⟩ := ih rest later
    · exact ⟨out,.inr (front ▸ second)⟩
    · exact ⟨out,.inr prev⟩

end Spine
end DCH.Merger.ReversePatch
