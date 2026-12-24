module

public import DCH.Merger.Machine.ReplaceTieStamp

import Mathlib.Tactic

/-! At creation follow each source header past the two leading frame cells, then advance once for each supplied occurrence. The trailing frame cells are never read. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct.Labelled
open Seeding Rim Tie
open PaperReplace.Extended (Domain)
open Bordered (State)
variable {f : Rim.Frame} {R H K : Finset Point} {Y : Inputs} {C : Tie.Coding R}
  {w z : Bordered.State f} {loc next : LocatorTable} {a b : Tie.Mark}
  {ms : List Tie.Mark}

def threadHead (w : Bordered.State f) (d : Bool) :=
  let src := w.store.source
  Word.ptr (headers src.l src.r d)

def stampSource (w : Bordered.State f) (d : Bool) (old : Labels) (ms : List Tie.Mark) : TimeM ℕ Labels := do
  let hop := step w.store.source.heap
  TimeM.tick 12
  stamp w.store.source.heap old (hop (hop (hop (threadHead w d)))) ms

theorem step_eq {h : Storage} {i : ℕ} {after : Word}
    (link : FingerTree.Code.read h i 1=some after) : step h (.ptr i)=after := by simp [step,link]

theorem advance {h : Storage} {i : ℕ} {x y : Cell} {xs : List Cell}
    (src : Thread h i (x::y::xs)) :
    step h (step h (step h (.ptr i)))=head xs := by
  have one := step_eq src.forward.1
  have two := step_eq src.forward.2.1
  have three := step_eq src.forward.2.2.1
  change step h (.ptr i)=.ptr x.addr at one
  change step h (.ptr x.addr)=.ptr y.addr at two
  rw [one,two,three]
  cases xs <;> rfl

theorem first_rows (f : Rim.Frame) (I : Inputs) (d : Bool) :
    ∃p q end_,(f.pad I).side d=p::q::(I.side d++end_) := by
  cases d
  · exact ⟨f.outer.left,f.inner.left,[f.inner.right,f.outer.right],by
      simp [Rim.Frame.pad,Inputs.side,Rim.Frame.left,Ends.wrap,List.append_assoc]⟩
  · exact ⟨f.hidden.left,f.gate.left,[f.gate.right,f.hidden.right],by
      simp [Rim.Frame.pad,Inputs.side,Rim.Frame.right,Ends.wrap,List.append_assoc]⟩

def address (C : Tie.Coding R) (w : Bordered.State f) (d : Bool) (a : Tie.Mark) :=
  w.base d (C.send a)

theorem stampSource_spec (ready : Bordered.rep w I loc)
    (entries : I.side d=ms.map C.send) (old : Labels) :
    (stampSource w d old ms).ret=write old (address C w d) ms ∧
    (stampSource w d old ms).time=16*ms.length+14 := by
  obtain ⟨rfl,valid,_⟩ := ready
  have main := Switch.sources (show w.store.model.Valid from valid).bridge
  have th := (Switch.source_thread main.primary d).1
  obtain ⟨_,state⟩ := main.primary.ready
  let xs := (Switch.layout w.store.model.source).source d
  have source : xs.map Cell.point=(f.pad w.inputs).side d := main.primary.points d
  obtain ⟨a,b,tail,shape⟩ := first_rows f w.inputs d
  rw [shape,entries] at source
  obtain ⟨x,z,cut,_,rest⟩ := List.map_eq_cons_iff.mp source
  obtain ⟨y,part,next,_,remaining⟩ := List.map_eq_cons_iff.mp rest
  obtain ⟨cells_,ys,pieces,rows,_⟩ := List.map_eq_append_iff.mp remaining
  rw [next,pieces] at cut
  change Thread _ _ xs at th
  have bases : cells_.map Cell.base=ms.map (address C w d) := by
    have ids : cells_.map Cell.base=cells_.map (w.base d ∘ Cell.point) := by
      apply List.map_congr_left
      intro c mc
      have mem : c∈xs := by rw [cut];exact .tail _ (.tail _ (List.mem_append_left _ mc))
      exact (state.base_id (d:=d) mem).symm
    rw [ids,←List.map_map,rows,List.map_map]
    rfl
  rw [cut] at th
  have visit : step w.store.source.heap (step w.store.source.heap
      (step w.store.source.heap (threadHead w d)))=head (cells_++ys) := advance th
  have chain : Chain w.store.source.heap 1 (cells_++ys) := th.cells.tail.tail
  have eq := stamp_fields (old:=old) chain bases
  simp only [stampSource,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,visit,eq.1,eq.2]
  exact ⟨trivial,by omega⟩

end Direct.Labelled

end DCH.Merger.Physical.PaperReplace
