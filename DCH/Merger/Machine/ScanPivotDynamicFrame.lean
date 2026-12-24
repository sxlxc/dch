module

public import DCH.Merger.Machine.ScanPivotDynamicSteady
import Mathlib.Tactic

/-! Frame all retained records in one secondary block against the same source splice, allowing changed candidate table offsets, neighbor data, shortcut geometry, endpoints and locator function. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Ordinary
open Exchange ReverseWing BridgeCode.Capture
variable {I U : Inputs} {d : Bool} {X : Finset Point} {w : Model I d X} {z : Model U d X}
  {v : SpliceView} {lo hi : Point} {dir : Bool} {handle k : ℕ}
  {reuse : Point → Option ℕ} {ans : CallResult (Model U d X)}
  {S T : Finset Point} {G H : Finset Shortcut} {book : List Descriptor}
  {a b : SiteEnd (I.side d).toFinset S G} {p q : SiteEnd (U.side d).toFinset T H}
  {old : HeldSites w.other a b} {next : HeldSites z.other p q}

def AddressFrame (w : Model I d X) (deleted : Point) (z : Model U d X) :=
  ∀(s : Slice (SiteInput (I.side d).toFinset)) (t : Slice (SiteInput (U.side d).toFinset)),
    s.data=w.other.data → t.data=z.other.data →
    s.items.map SiteInput.p=t.items.map SiteInput.p →
    deleted∉s.items.map SiteInput.p → segmentOf (layout w d) s=segmentOf (layout z d) t

private theorem labels (ok : w.Valid) :
    (Creation.cells d w.source.A w.source.B).map Cell.point=UpperChain (I.side d).toFinset := by
  obtain ⟨_,rep⟩ := ok.bridge.ready
  rw [←ok.legal.side_canonical]
  exact rep.side_points _

theorem frame_of_edit {p : Point} {L : List Point}
    (edit : CandidateRead.Delivered w handle lo p hi L reuse ans)
    (ok : w.Valid) (after : ans.state.Valid) : AddressFrame w p ans.state := by
  obtain ⟨_,_,_,issued,_⟩ := edit
  exact fun _ _ => stable issued (labels ok) (labels after)

theorem on_wing {r : Exchange.Record w.other S G} {y : Exchange.Record z.other T H}
    (frame : AddressFrame w v.old z) (after : z.Valid)
    (side : ReverseWing v (I.side d).toFinset (U.side d).toFinset lo hi dir)
    (left : OnWing (d:=dir) (l:=lo) (r:=hi) r.lo.point.1)
    (right : OnWing (d:=dir) (l:=lo) (r:=hi) r.hi.point.1)
    (same : Key r=Key y) {rec_ : Descriptor}
    (old : ExactRoot w.source.heap (layout w d) r rec_ k) :
    ExactRoot z.source.heap (layout z d) y rec_ k := by
  obtain ⟨l,r',t,e⟩ := Key.projections same
  refine old.move (Junction.stored after).2
    (frame _ _ r.handle.active.frame.backing y.handle.active.frame.backing ?_ ?_) t e
  · rw [r.handle.active.valid.1.points,y.handle.active.valid.1.points,←l,←r']
    exact (side.closed_part _ _ left right).symm
  · intro used
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp used
    have point := r.handle.active.valid.1.contained _ hp
    rw [eq] at point
    cases dir
    · exact side.bounds_old.1.not_ge (point.2.trans right)
    · exact side.bounds_old.2.not_ge (left.trans point.1)

theorem Book.on_wing (frame : AddressFrame w v.old z) (after : z.Valid)
    (side : ReverseWing v (I.side d).toFinset (U.side d).toFinset lo hi dir)
    (left : OnWing (d:=dir) (l:=lo) (r:=hi) a.point.1)
    (right : OnWing (d:=dir) (l:=lo) (r:=hi) b.point.1)
    (same : tokens next=tokens old)
    (held : Book w.source.heap (layout w d) old book k) :
    Book z.source.heap (layout z d) next book k := by
  induction old generalizing book k p q with
  | done =>
    cases next with
    | done => cases held; exact .nil
    | step => contradiction
  | @step a c b head tail ih =>
    have mid : OnWing (d:=dir) (l:=lo) (r:=hi) c.point.1 := by
      cases dir
      · exact tail.order.trans right
      · exact left.trans head.order.1.le
    cases next with
    | done => contradiction
    | step next_ rest =>
      obtain ⟨eq,tailEq⟩ := List.cons.inj same
      cases held with
      | cons first later =>
        exact .cons (Ordinary.on_wing (r:=⟨a,c,head⟩) (y:=⟨p,_,next_⟩) (S:=S) (G:=G) (T:=T) (H:=H) frame after side left mid eq.symm first)
          (ih mid right tailEq later)

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
