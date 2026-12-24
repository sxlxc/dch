module

public import DCH.Merger.Machine.ScanPivotDynamicFeed
import Mathlib.Tactic

/-! The active reverse gap on either side follows from an actual step and its JoinRead. No separate transcript, post-splice keys, packet addresses or elapsed query budget are assumed. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open Dynamic TreeSplitter Reestablish BridgeCode.Capture

variable {I U : Inputs} {d : Bool} {X : Finset Point} {w : Model I d X}
  {lo hi lower upper : Point} {v : SpliceView} {handle csp : ℕ} {reuse : Point → Option ℕ}
  {ans : CallResult (Model U d X)}
  {T : Finset Point} {G : Finset Shortcut}
  {a b : PointCertificate (I.side d).toFinset T G} {e g : EdgeEquality (I.side d).toFinset T G}
  {L : Archived w.other (.selected a) (.equality e)}
  {R : Archived w.other (.equality g) (.selected b)}
  {p q : PointCertificate (U.side d).toFinset T G} {x : ℝ} {finger : Cursor (UpperChain (discretize T G)) x}
  {ready : HeldSites ans.state.other (.selected p) (.selected q)} {time : ℕ}
  {l r : Tower Ptr 0}

def Core (w : Model I d X) (ans : CallResult (Model U d X)) (handle : ℕ) (v : SpliceView)
    (reuse : Point → Option ℕ)
    (L : Archived w.other (.selected a) (.equality e))
    (R : Archived w.other (.equality g) (.selected b)) (l r : Tower Ptr 0)
    (ready : HeldSites ans.state.other (.selected p) (.selected q))
    (book : List Ordinary.Descriptor) (work after : ℕ) : Prop :=
  ∃(t m : Mem) (packet : List Ptr) (k : ℕ)
      (arr : AlignedArray (UpperChain (discretize T G)) p.origin.1 q.origin.1),
    SourceRun w.source.heap d handle v.fresh reuse t m ∧ Packet m packet (2*v.fresh.length+1) ∧
    packet.length=v.fresh.length ∧
    let z : Joined Ptr := ⟨l,packet,r⟩
    let full := ans.state.other.joinSlice L.saved.rows.first (L.saved.rows.size+v.fresh.length+R.saved.rows.size)
    let xs := segmentOf (layout ans.state d) full
    z.rows=xs.map Ptr.cell ∧
    Window ans.state.source.heap ans.state.loc full xs ∧
    Fulfil ans.state.source.heap ans.state.loc xs p q z ans.state.other arr ready book k after ∧
    work=2*v.fresh.length+1+4+k

theorem core (edit : v.Valid (I.side d).toFinset (U.side d).toFinset)
    (left : v.leftEnd=some lo) (right : v.rightEnd=some hi)
    (low : e.point.1∈Set.Ioo lo.1 v.old.1) (high : g.point.1∈Set.Ioo v.old.1 hi.1)
    (prior : w.Valid) (after : ans.state.Valid)
    (call : CandidateRead.Delivered w handle lower v.old upper v.fresh reuse ans)
    (leftLayout : items l=(segmentOf (layout w d) L.saved.rows).map Ptr.cell)
    (rightLayout : items r=(segmentOf (layout w d) R.saved.rows).map Ptr.cell)
    (join : JoinRead v L R finger ready time) :
    ∃book k n,Core w ans handle v reuse L R l r ready book k n ∧
      Held ans.state.source.heap ans.state.loc ready book n ∧
      Ordinary.Book ans.state.source.heap (layout ans.state d) ready book n ∧
      k+n≤Dynamic.bank l+Dynamic.bank r+160*v.fresh.length+104+20068*time := by
  obtain ⟨t,m,packet,begin_,gather_,len,win,keys_,seq,ls,rs⟩ :=
    feed edit left right low high prior after call leftLayout rightLayout
  obtain ⟨arr,base,setup,charge,elapsed,_,ran,rfl⟩ := join
  obtain ⟨book,k,n,visits,installed,saved,paid⟩ := execute (tape:=layout ans.state d) rfl win keys_ seq ls rs ran
  refine ⟨_,_,_,⟨_,_,_,_,_,begin_,gather_,len,seq,win,visits,rfl⟩,installed,saved,?_⟩
  change _≤Dynamic.bank l+Dynamic.bank r+158*packet.length+99+20068*elapsed at paid
  omega

theorem run (step : w.Step (w.loc v.old) v.fresh reuse csp ans)
    (prior : w.Valid) (after : ans.state.Valid) (legal : LegalReplace I d v.old v.fresh)
    (gone : v.old∉v.fresh)
    (edit : v.Valid (I.side d).toFinset (U.side d).toFinset)
    (left : v.leftEnd=some lo) (right : v.rightEnd=some hi)
    (low : e.point.1∈Set.Ioo lo.1 v.old.1) (high : g.point.1∈Set.Ioo v.old.1 hi.1)
    (leftLayout : items l=(segmentOf (layout w d) L.saved.rows).map Ptr.cell)
    (rightLayout : items r=(segmentOf (layout w d) R.saved.rows).map Ptr.cell)
    (join : JoinRead v L R finger ready time) :
    ∃book k n,Core w ans (w.loc v.old) v reuse L R l r ready book k n ∧
      Held ans.state.source.heap ans.state.loc ready book n ∧
      Ordinary.Book ans.state.source.heap (layout ans.state d) ready book n ∧
      k+n≤Dynamic.bank l+Dynamic.bank r+160*v.fresh.length+104+20068*time := by
  obtain ⟨_,_,call⟩ := step.candidates prior legal gone
  exact core edit left right low high prior after call leftLayout rightLayout join

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
