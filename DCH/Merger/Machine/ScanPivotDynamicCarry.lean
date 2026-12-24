module

public import DCH.Merger.Machine.ScanPivotDynamicStep
import Mathlib.Tactic

/-! Reusing a saved cell after a role change costs no tree traversal. Its digit account, all separator handles, any interrupted probe, and its four boundary fingers survive under the same address frame and token. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Ordinary
open Dynamic
open ProbeTree.Replay

variable {S T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd S T G}
  {s : PayloadState S} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {f : PayloadQuery s p q} {z : Index} {spent : ℕ} {old : Ptr → Bool × Bool}

variable {R : Finset Point} {next : PayloadState R} {later : Storage} {loc' : Point → ℕ}
  {record : Descriptor} {amount : ℕ}

theorem Ready.carry (ready : Ready heap xs s record amount)
    (same : numericToken s=numericToken next) (win : Window later loc' next.rows xs)
    {a b : Option Point} (bits : next.rows.Realizes (fun u => u.test a b) next.old) :
    Ready later xs next record amount := by
  cases ready with
  | @ordinary z spent _ _ index_ _ =>
    rw [same] at index_ ⊢
    exact .ordinary (.exits a b) index_ (win.marks bits)
  | @joined z l h start _ eq index_ =>
    have charge := (Junction.transported same index_.live xs).2.1
    rw [same,charge]
    exact .joined eq (index_.carry same)

open ReverseWing
variable {I U : Inputs} {d : Bool} {X : Finset Point} {w : Model I d X}
  {lo hi : Point} {L : List Point} {handle : ℕ} {reuse : Point → Option ℕ}
  {ans : CallResult (Model U d X)}

theorem frame {v : SpliceView} {l r : Point} {dir : Bool}
    {u y : SiteEnd (I.side d).toFinset S G}
    (edit : CandidateRead.Delivered w handle lo v.old hi L reuse ans)
    (ok : w.Valid) (after : ans.state.Valid)
    (side : ReverseWing v (I.side d).toFinset (U.side d).toFinset l r dir)
    (hu : Before (l:=l) (r:=r) (d:=dir) u.point.1)
    (hy : Before (l:=l) (r:=r) (d:=dir) y.point.1)
    (old : Archived w.other u y)
    (ready : Ready w.source.heap (segmentOf (layout w d) old.saved.rows) old.saved record amount) :
    ∃next : Archived ans.state.other (side.endpoint u hu) (side.endpoint y hy),
      next.saved.rows=ReverseWing.rebase (d:=dir) (v:=v) ans.state.other old.saved.rows ∧
      next.cell.energy=old.cell.energy ∧
      let ys := segmentOf (layout ans.state d) next.saved.rows
      Window ans.state.source.heap ans.state.loc next.saved.rows ys ∧
      Ready ans.state.source.heap ys next.saved record amount := by
  cases ready with
  | @ordinary z spent _ _ index_ _ =>
    obtain ⟨next,rows,energy,_,win,loaded,charge,bits⟩ := transported edit ok after side hu hy old index_
    rw [←charge]
    exact ⟨_,rows,energy,win,.ordinary (.exits ..) loaded bits⟩
  | @joined z a b start header eq index_ =>
    obtain ⟨next,rows,_,token,cost⟩ := side.saved hu hy old ans.state.other
    obtain ⟨_,_,keys,_⟩ := side.rebase_spec old.saved.rows old.valid.1 old.frame hu hy
      old.valid.2.1.1.le ans.state.other
    have avoid : v.old ∉ old.saved.rows.items.map SiteInput.p := by
      intro found
      obtain ⟨c,m,hc⟩ := List.mem_map.mp found
      have far := side.within hu hy (old.valid.1.contained c m)
      rw [hc] at far
      have bounds := side.bounds_old
      cases dir
      · exact bounds.1.not_gt far
      · exact bounds.2.not_gt far
    have delivered := preserved edit ok after old.saved next.saved old.frame.backing
      next.frame.backing (by rw [rows];exact keys.symm) avoid token.symm a b start index_.live
    obtain ⟨_,win,_,_,_⟩ := delivered
    let ys := segmentOf (layout ans.state d) next.saved.rows
    have ids : segmentOf (layout w d) old.saved.rows=ys := by
      obtain ⟨_,_,_,issued,_⟩ := edit
      exact stable issued (by
        obtain ⟨_,rep⟩ := ok.bridge.ready
        rw [←ok.legal.side_canonical]
        exact rep.side_points _) (by
        obtain ⟨_,rep⟩ := after.bridge.ready
        rw [←after.legal.side_canonical]
        exact rep.side_points _) old.frame.backing next.frame.backing
        (by rw [rows];exact keys.symm) avoid
    refine ⟨next,rows,cost,?_⟩
    change Window _ _ _ ys ∧ Ready _ ys _ _ _
    rw [←ids]
    exact ⟨win,Ready.carry (heap:=w.source.heap) (.joined eq index_) token.symm win next.valid.2.2.1⟩

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
