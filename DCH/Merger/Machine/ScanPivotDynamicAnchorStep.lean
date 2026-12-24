module

public import DCH.Merger.Machine.ScanPivotDynamicRestart
import Mathlib.Tactic

/-! The old outward attachment supplies the actual first invocation, including open, suspended numeric, and suspended joined cells. The new list of issued descriptors starts from this invocation. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps
open Ordinary Dynamic Reestablish ReverseWing
variable {I U : Inputs} {d : Bool} {X : Finset Point} {w : Model I d X} {z : Model U d X}
  {v : SpliceView} {T : Finset Point} {G : Finset Shortcut}
  {a b : SiteEnd (I.side d).toFinset T G} {p q : SiteEnd (U.side d).toFinset T G}
  {lo hi : Point} {dir : Bool} {patch : Corrections}
  {record : Descriptor} {before : ℕ} {cell : HeldCell w.other a b}
  {ready : HeldSites z.other p q} {time : ℕ}
  {x : ℝ} {finger : Cursor (UpperChain (discretize T G)) x}

theorem anchor_step (side : ReverseWing v (I.side d).toFinset (U.side d).toFinset lo hi dir)
    (prior : w.Valid) (after : z.Valid)
    (frame : AddressFrame w v.old z) (cache : Reflects w v.old z patch)
    (first : OnWing (l:=lo) (r:=hi) (d:=dir) a.point.1)
    (last : OnWing (l:=lo) (r:=hi) (d:=dir) b.point.1)
    (edge : AtEdge p q → AtEdge a b)
    (old : ExactRoot w.source.heap (layout w d) ⟨a,b,cell⟩ record before)
    (tag : Strong record (token cell)) (run : AnchorRead v dir finger cell ready time) :
    ∃book k n,AnchorStep patch z.source.heap z.loc (layout z d) z.other record before ready book k n ∧
      Checked z.source.heap (layout z d) ready book n ∧ k+n≤before+20068*time := by
  obtain ⟨array,setup,steps,_,call,rfl⟩ := run
  cases call with
  | numeric log src query =>
    cases src with
    | cached arc reuse =>
      obtain ⟨_,_,init,one,fee,mode⟩ :=
        armed side prior after frame cache first last edge old log.query.source reuse
      obtain ⟨_,_,back⟩ := wing_slice side frame first last arc
      rw [←log.query.source] at back
      obtain ⟨_,_,_,go,bill⟩ := initial_query query ((Junction.stored after).2.slice back) init
      have placed := (go.issued.restricted (tape:=layout z d) rfl one).keep log.retained
      exact ⟨_,_,_,.ordinary mode fee go log.retained,checked_cells log.retained placed,by omega⟩
    | plain state regular =>
      obtain ⟨j,_,_,_,_,_,stored,_⟩ := tag
      exact (regular ⟨j,stored⟩).elim
  | @resumed a b read sep prev shape base state keys j exact_ p q job log arr ticks go =>
    let c := HeldCell.joined a b read state sep prev shape base keys
    have held : Ready w.source.heap (segmentOf (layout w d) prev) c.active.saved record before := by
      cases old.1 with
      | suspended ok => exact ok
      | boundary no _ => simp [signal] at no
    have tagged : Strong record (.gap state.keys (.joined j)) := by
      rw [←exact_]
      exact tag
    obtain ⟨tree,_,_,_,_,mode,seq,l,h,budget⟩ := restart held tagged
    obtain ⟨_,same,back⟩ := wing_slice side frame first last c.active
    change segmentOf (layout w d) prev=segmentOf (layout z d)
      (rebase (v:=v) (d:=dir) z.other prev) at same
    rw [same] at seq
    obtain ⟨_,_,_,run,output,bill⟩ := repeat_query (tape:=layout z d)
      (can_read job ⟨p.origin,p.rays⟩) rfl ((Junction.stored after).2.slice job.frame.backing)
      (resumed_keys job) seq l h go
    exact ⟨_,_,_,.special (full:=rebase (v:=v) (d:=dir) z.other prev) mode run,output,by omega⟩

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
