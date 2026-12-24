module

public import DCH.Merger.Machine.ScanPivotDynamicMappedExtension
public import DCH.Merger.Machine.ScanPivotDynamicStamped
import Mathlib.Tactic

/-! Extend one already resident tower with a prefix or suffix of the incoming batch. The same source registers provide its actual cells and the post-state candidate table provides its geometric rows. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps
open Dynamic TreeSplitter Reestablish BridgeCode.Capture

variable {I U : Inputs} {d : Bool} {X : Finset Point} {w : Model I d X}
  {lo hi lower upper : Point} {v : SpliceView} {handle : ℕ} {reuse : Point → Option ℕ}
  {ans : CallResult (Model U d X)}
  {T : Finset Point} {G : Finset Shortcut} {dir : Bool}
  {old : Slice (SiteInput (I.side d).toFinset)}
  {p q : SiteEnd (U.side d).toFinset T G}
  {col x : ℝ} {finger : Cursor (UpperChain (discretize T G)) x}
  {ready : HeldSites ans.state.other p q} {time : ℕ} {tree : Tower Ptr 0}

def Enlarged (w : Model I d X) (ans : CallResult (Model U d X)) (handle : ℕ) (v : SpliceView)
    (reuse : Point → Option ℕ) (dir : Bool) (old : Slice (SiteInput (I.side d).toFinset))
    (col : ℝ) (tree : Tower Ptr 0) {p q : SiteEnd (U.side d).toFinset T G}
    (ready : HeldSites ans.state.other p q)
    (book : List Ordinary.Descriptor) (work after : ℕ) : Prop :=
  ∃(t m : Mem) (packet : List Ptr) (k : ℕ)
      (arr : AlignedArray (UpperChain (discretize T G)) p.point.1 q.point.1), ∃bands,
    SourceRun w.source.heap d handle v.fresh reuse t m ∧ Packet m packet (2*v.fresh.length+1) ∧
    let next := extendTree dir tree packet v.fresh col
    let full := v.extensionSlice dir ans.state.other old.first old.past col
    let xs := segmentOf (layout ans.state d) full
    items next.1=xs.map Ptr.cell ∧
    Ordinary.Issued ans.state.source.heap ans.state.loc (discretize T G) p q (.fresh full)
      arr bands xs (Ordinary.vacant next.1) (Dynamic.bank next.1) book k after ∧
    KeptPayloads ans.state.other bands ready ∧ work=2*v.fresh.length+1+next.2+k

theorem enlarge (edit : v.Valid (I.side d).toFinset (U.side d).toFinset)
    (left : v.leftEnd=some lo) (base : AtHole v dir old)
    (prior : w.Valid) (after : ans.state.Valid)
    (call : CandidateRead.Delivered w handle lower v.old upper v.fresh reuse ans)
    (table : old.data=w.other.data)
    (held : items tree=(segmentOf (layout w d) old).map Ptr.cell)
    (extend_ : ExtendRead v dir old col finger ready time) :
    ∃book k n,Enlarged w ans handle v reuse dir old col tree ready book k n ∧
      Checked ans.state.source.heap (layout ans.state d) ready book n ∧
      k+n≤Dynamic.bank tree+13*v.fresh.length+7+20068*time := by
  obtain ⟨t,m,first,⟨pre,tail,fresh,a,b,c,_,was,now,data_,_,mid,_,live,seven,eight,_⟩,_⟩ := call
  obtain ⟨_,rep⟩ := prior.bridge.ready
  have keys_ : (cells d w.source.A w.source.B).map Cell.point=UpperChain (I.side d).toFinset := by
    rw [←prior.legal.side_canonical]
    exact rep.side_points _
  have pos := Ordinary.offset edit left keys_ was mid
  have len : fresh.length=v.fresh.length := by simpa using congrArg List.length data_
  have n₀ : (cells d w.source.A w.source.B).length=old.data.size := by
    rw [table]
    simpa [layout] using congrArg List.length (Junction.stored prior).2.labels
  have n₁ : (cells d ans.state.source.A ans.state.source.B).length=ans.state.other.data.size := by
    simpa [layout] using congrArg List.length (Junction.stored after).2.labels
  let packet := (fresh.map Cell.addr).map Ptr.cell
  let next := extendTree dir tree packet v.fresh col
  let full := v.extensionSlice dir ans.state.other old.first old.past col
  let xs := segmentOf (layout ans.state d) full
  have info : items next.1=xs.map Ptr.cell ∧
      next.2+Dynamic.bank next.1≤Dynamic.bank tree+11*v.fresh.length+6 := by
    simp only [segmentOf,layout,←List.map_drop,←List.map_take,List.map_map] at held
    simpa only [next,packet,xs,full,segmentOf,layout,←List.map_drop,←List.map_take,List.map_map]
      using mapped_extension (x:=col) (Ptr.cell ∘ Cell.addr) base pos len was now n₀ n₁ held
  rw [now] at live
  have got := gather_packet live seven eight
  rw [len] at got
  have win : Window ans.state.source.heap ans.state.loc full xs := (Junction.stored after).2.slice rfl
  obtain ⟨arr,bands,setup,steps,_,run,kept,rfl⟩ := extend_
  obtain ⟨_,k,_,go,_,bill⟩ := Ordinary.refine_arms run win (.fresh win info.1)
  exact ⟨_,2*v.fresh.length+1+next.2+k,_,⟨t,m,packet,_,arr,bands,first,got,info.1,go,kept,rfl⟩,
    checked_cells kept ((go.addresses (tape:=layout ans.state d) rfl trivial).keep kept),
    by have fee := info.2;omega⟩

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
