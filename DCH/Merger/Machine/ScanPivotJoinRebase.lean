module

public import DCH.Merger.Machine.ScanPivotJoinFrame
import Mathlib.Tactic

/-! The actual direct source transition gives a frame rule for every retained reverse search, even if the splice shifts the numeric row offsets. The resulting cache and its account are unchanged and ready for use on the new heap. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open BridgeCode.Capture

variable {I U : Inputs} {d : Bool} {X : Finset Point} {w : Model I d X}
  {p lo hi : Point} {L : List Point} {handle : ℕ} {reuse : Point → Option ℕ}
  {ans : CallResult (Model U d X)}
local notation "left_" => List.toFinset (Inputs.side I d)
local notation "right_" => List.toFinset (Inputs.side U d)

def Preserved (w : Model I d X) (p : Point) (z : Model U d X) :=
  ∀(s : PayloadState (left_)) (t : PayloadState (right_)),
    s.rows.data=w.other.data → t.rows.data=z.other.data →
    s.rows.items.map SiteInput.p=t.rows.items.map SiteInput.p →
    p∉s.rows.items.map SiteInput.p → numericToken s=numericToken t →
    ∀(a b : ℕ) (start : Bool), Prepared s a b start →
      let xs := segmentOf (layout w d) s.rows
      let ys := segmentOf (layout z d) t.rows
      Window w.source.heap w.loc s.rows xs ∧ Window z.source.heap z.loc t.rows xs ∧
      Prepared t a b start ∧ opening s a b start=opening t a b start ∧
      mount xs a b start (numericToken s)=mount ys a b start (numericToken t)

private theorem labels (ok : w.Valid) :
    (cells d w.source.A w.source.B).map Cell.point=UpperChain (left_) := by
  obtain ⟨_,rep⟩ := ok.bridge.ready
  rw [←ok.legal.side_canonical]
  exact rep.side_points _

theorem preserved (delivered : CandidateRead.Delivered w handle lo p hi L reuse ans)
    (ok : w.Valid) (after : ans.state.Valid) : Preserved w p ans.state := by
  obtain ⟨_,_,_,issued,_⟩ := delivered
  intro s t base next points gone token a b start ready xs ys
  have eq : xs=ys := stable issued (labels ok) (labels after) base next points gone
  have fresh : Window ans.state.source.heap ans.state.loc t.rows ys :=
    (stored after).2.slice next
  have prior : Window w.source.heap w.loc s.rows xs := (stored ok).2.slice base
  rw [←eq] at fresh ⊢
  exact ⟨prior,fresh,transported token ready xs⟩

open ReverseWing

theorem wing {S : Finset Point} {G : Finset Shortcut} {v : SpliceView}
    {l r : Point} {dir : Bool} {u y : SiteEnd (left_) S G} {z : Model U d X}
    (edit : Preserved w v.old z) (side : ReverseWing v (left_) (right_) l r dir)
    (hu : Before (l:=l) (r:=r) (d:=dir) u.point.1)
    (hy : Before (l:=l) (r:=r) (d:=dir) y.point.1)
    (old : Archived w.other u y) {a b : ℕ} {start : Bool} (ready : Prepared old.saved a b start) :
    ∃next : Archived z.other (side.endpoint u hu) (side.endpoint y hy),
      next.saved.rows=ReverseWing.rebase (d:=dir) (v:=v) z.other old.saved.rows ∧
      next.cell.energy=old.cell.energy ∧
      let xs := segmentOf (layout w d) old.saved.rows
      let ys := segmentOf (layout z d) next.saved.rows
      Window w.source.heap w.loc old.saved.rows xs ∧ Window z.source.heap z.loc next.saved.rows xs ∧
      Prepared next.saved a b start ∧ opening old.saved a b start=opening next.saved a b start ∧
      mount xs a b start (numericToken old.saved)=mount ys a b start (numericToken next.saved) := by
  obtain ⟨next,rows,_,token,cost⟩ := side.saved hu hy old z.other
  obtain ⟨_,_,keys,_⟩ := side.rebase_spec old.saved.rows old.valid.1 old.frame hu hy
    old.valid.2.1.1.le z.other
  refine ⟨next,rows,cost,edit _ _ old.frame.backing next.frame.backing (by rw [rows];exact keys.symm)
    ?_ token.symm a b start ready⟩
  intro found
  obtain ⟨c,m,hc⟩ := List.mem_map.mp found
  have far := side.within hu hy (old.valid.1.contained c m)
  rw [hc] at far
  have bounds := side.bounds_old
  cases dir
  · exact bounds.1.not_gt far
  · exact bounds.2.not_gt far

end DCH.Merger.Physical.PaperReplace.Direct.Junction
