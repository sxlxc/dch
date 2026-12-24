module

public import DCH.Merger.Machine.ScanPivotDynamicDoubled
import Mathlib.Tactic

/-! Post-splice memory after the source run supplies both the inserted packet and the test bits. This is for the predecessor and successor contacts in the double-cut case of JoinRead. -/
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

private theorem labels (ok : w.Valid) :
    (cells d w.source.A w.source.B).map Cell.point=UpperChain (I.side d).toFinset := by
  obtain ⟨_,rep⟩ := ok.bridge.ready
  rw [←ok.legal.side_canonical]
  exact rep.side_points _

theorem feed (edit : v.Valid (I.side d).toFinset (U.side d).toFinset)
    (left : v.leftEnd=some lo) (right : v.rightEnd=some hi)
    (low : e.point.1∈Set.Ioo lo.1 v.old.1) (high : g.point.1∈Set.Ioo v.old.1 hi.1)
    (prior : w.Valid) (after : ans.state.Valid)
    (call : CandidateRead.Delivered w handle lower v.old upper v.fresh reuse ans)
    (leftLayout : items l=(segmentOf (layout w d) L.saved.rows).map Ptr.cell)
    (rightLayout : items r=(segmentOf (layout w d) R.saved.rows).map Ptr.cell) :
    ∃(t m : Mem) (packet : List Ptr),
      SourceRun w.source.heap d handle v.fresh reuse t m ∧ Packet m packet (2*v.fresh.length+1) ∧
      packet.length=v.fresh.length ∧
      let z : Joined Ptr := ⟨l,packet,r⟩
      let full := ans.state.other.joinSlice L.saved.rows.first (L.saved.rows.size+v.fresh.length+R.saved.rows.size)
      let xs := segmentOf (layout ans.state d) full
      let j := SplitterJoin.join (OpenBoundary.window L).block.ends
        (OpenBoundary.window R).block.ends (v.fresh.map Prod.fst)
      Window ans.state.source.heap ans.state.loc full xs ∧
      (OpenBoundary.window L).block.items++v.fresh.map Prod.fst++(OpenBoundary.window R).block.items=
        full.items.map (fun u => u.p.1) ∧
      z.rows=xs.map Ptr.cell ∧ z.start=j.blocks.left.size ∧ z.stop=j.stop := by
  obtain ⟨frame,seq⟩ := keys edit left right L R low high ans.state.other
  have l_ : v.old∉L.saved.rows.items.map SiteInput.p := by
    intro used
    obtain ⟨p,hp,name⟩ := List.mem_map.mp used
    have near : p.p.1≤e.point.1 := (L.valid.1.contained _ hp).2
    rw [name] at near
    exact low.2.not_ge near
  have r_ : v.old∉R.saved.rows.items.map SiteInput.p := by
    intro used
    obtain ⟨p,hp,name⟩ := List.mem_map.mp used
    have near : g.point.1≤p.p.1 := (R.valid.1.contained _ hp).1
    rw [name] at near
    exact high.1.not_ge near
  obtain ⟨t,m,begin_,post,_⟩ := call
  have order := seq
  rw [(OpenBoundary.window L).records,(OpenBoundary.window R).records] at order
  obtain ⟨packet,gather_,len,ordered⟩ := aligned post (labels prior) (labels after)
    L.frame.backing R.frame.backing frame.backing l_ r_ order
  have oldWin := (stored prior).2.slice L.frame.backing
  let j := SplitterJoin.join (OpenBoundary.window L).block.ends
    (OpenBoundary.window R).block.ends (v.fresh.map Prod.fst)
  have ls : (items l).length=j.blocks.left.size := by
    change _=(OpenBoundary.window L).block.ends.size
    rw [leftLayout,List.length_map,oldWin.length,(OpenBoundary.window L).size]
  refine ⟨t,m,packet,begin_,gather_,len,(stored after).2.slice frame.backing,seq,?_,ls,?_⟩
  · change items l++packet++items r=_
    rw [leftLayout,rightLayout]
    exact ordered
  · change (items l).length+packet.length=j.stop
    rw [ls,len,j.stop_ok]
    change _=j.blocks.left.size+(v.fresh.map Prod.fst).length
    rw [List.length_map]

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
