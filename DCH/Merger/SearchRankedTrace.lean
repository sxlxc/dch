module

public import DCH.Merger.SearchSpanCount
import Mathlib.Tactic

/-! Phase II retains the positions of the detached blocks relative to the two working guards. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex OracleArray TreeSplitter Reestablish
open scoped Classical

variable {S V T : Finset Point} {G K : Finset Shortcut} {source : CandidateTable V}
  {tab : CandidateTable T} {v : SpliceView} {low high : Point} {i j work : ℕ}
  {was : List (HeldSegment S K source)} {stream : List (SiteBand S T G)}
  {core out rest : List (HeldSegment S K tab)}
local notation "Prior" => HeldSegment S K source
local notation "Block" => HeldSegment S K tab

def Ranked (v : SpliceView) (low high : Point) (was : List Prior) (out rest : List Block)
    (i j : ℕ) : Prop :=
  ∃left right, Detached v low high was left right ∧ Published left right out rest ∧
    i=left.length+(inward v false low).toNat ∧ j=(inward v true high).toNat+right.length

theorem Ranked.restored (h : Ranked v low high was out rest i j) :
    Restored v low high was out rest := by
  obtain ⟨left,right,old,pub_,_⟩ := h
  exact ⟨left,right,old,pub_⟩

def LocatedTrace (v : SpliceView) (low high : Point) (was : List Prior)
    (stream : List (SiteBand S T G)) (core out : List Block) (work i j : ℕ) : Prop :=
  ∀read : GuardAccess, read.Valid S V G K →
    ∃patch time, MarginRun v read low high was stream core patch time ∧
      Ranked v low high was patch out i j ∧
      time≤34*work+40*volume (UpperChain (discretize S K)) stream+5*v.fresh.length+12*stream.length+2426

theorem LocatedTrace.forget (t : LocatedTrace v low high was stream core rest work i j) :
    MarginTrace v low high was stream core rest work := by
  intro read ok
  obtain ⟨patch,time,ran,frame,bill⟩ := t read ok
  exact ⟨patch,time,ran,frame.restored,bill⟩

theorem MiddleTrace.locate {left right : List Prior}
    (t : MiddleTrace v low high was stream core out work)
    (cut : Detached v low high was left right) (copy : Published left right out rest)
    (pos : i=left.length+(inward v false low).toNat ∧ j=(inward v true high).toNat+right.length) :
    LocatedTrace v low high was stream core rest work i j := by
  intro read ok
  obtain ⟨n,ran,bill⟩ := t read ok
  exact ⟨out,n,ran,⟨left,right,cut,copy,pos⟩,bill⟩

end DCH.Merger.Historical
