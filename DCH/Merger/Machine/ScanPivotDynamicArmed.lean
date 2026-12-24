module

public import DCH.Merger.Machine.ScanPivotDynamicRestricted
public import DCH.Merger.Machine.ScanPivotDynamicStamped
import Mathlib.Tactic

/-! Transport an outward old cursor to the new source. A guard touching an equality starts with its old tower. A selected pair uses its actual retained state, with the original two tests available at each affected address. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open Ordinary Reestablish ReverseWing Dynamic
variable {I U : Inputs} {d : Bool} {X : Finset Point} {w : Model I d X} {z : Model U d X}
  {v : SpliceView} {T : Finset Point} {G : Finset Shortcut}
  {a b : SiteEnd (I.side d).toFinset T G} {p q : SiteEnd (U.side d).toFinset T G}
  {lo hi : Point} {dir : Bool} {patch : Corrections}
  {record : Descriptor} {before : ℕ}

theorem wing_slice (side : ReverseWing v (I.side d).toFinset (U.side d).toFinset lo hi dir)
    (frame : AddressFrame w v.old z)
    (first : OnWing (l:=lo) (r:=hi) (d:=dir) a.point.1)
    (last : OnWing (l:=lo) (r:=hi) (d:=dir) b.point.1)
    (arc : Archived w.other a b) :
    let next := rebase (d:=dir) (v:=v) z.other arc.saved.rows
    v.old∉arc.saved.rows.items.map SiteInput.p ∧
    segmentOf (layout w d) arc.saved.rows=segmentOf (layout z d) next ∧
    next.data=z.other.data := by
  obtain ⟨_,new_,keys,_⟩ := side.rebase_closed arc.saved.rows arc.valid.1 arc.frame first last
    arc.valid.2.1.1.le z.other
  have clean : v.old∉arc.saved.rows.items.map SiteInput.p := by
    intro found
    obtain ⟨c,h,eq⟩ := List.mem_map.mp found
    have hit := arc.valid.1.contained c h
    rw [eq] at hit
    cases dir
    · exact side.bounds_old.1.not_ge (hit.2.trans last)
    · exact side.bounds_old.2.not_ge (first.trans hit.1)
  exact ⟨clean,frame _ _ arc.frame.backing new_.backing keys.symm clean,new_.backing⟩

theorem armed {arc : Archived w.other a b} {s : PayloadState (U.side d).toFinset}
    (side : ReverseWing v (I.side d).toFinset (U.side d).toFinset lo hi dir)
    (prior : w.Valid) (after : z.Valid)
    (frame : AddressFrame w v.old z) (cache : Reflects w v.old z patch)
    (first : OnWing (l:=lo) (r:=hi) (d:=dir) a.point.1)
    (last : OnWing (l:=lo) (r:=hi) (d:=dir) b.point.1)
    (edge : AtEdge p q → AtEdge a b)
    (old : ExactRoot w.source.heap (layout w d) ⟨a,b,.payload arc⟩ record before)
    (source_ : s.rows=rebase (v:=v) (d:=dir) z.other arc.saved.rows)
    (start : ReusesSearch a b arc.saved (rebase (v:=v) (d:=dir) z.other arc.saved.rows) s) :
    ∃out n,Armed patch z.source.heap (segmentOf (layout z d) s.rows) s out n ∧
      (AtEdge p q → Single out) ∧ n≤before ∧
      (out=record ∨ ∃root,record=.ordinary root ∧ out=vacant root.tree) := by
  obtain ⟨clean,aligned,backing⟩ := wing_slice side frame first last arc
  rw [←source_] at aligned backing
  have win := (Junction.stored after).2.slice backing
  rcases anchored_query start with ⟨cross,fresh⟩|⟨offL,offR,same⟩
  · obtain ⟨root,rfl,seq,bill⟩ := old.open_tree cross
    change items root.tree=(segmentOf (layout w d) arc.saved.rows).map Ptr.cell at seq
    rw [aligned] at seq
    subst s
    exact ⟨_,_,.intact (.fresh win seq),fun _ => trivial,bill,.inr ⟨_,rfl,rfl⟩⟩
  · refine ⟨record,before,?_,fun h => old.2 (edge h),le_rfl,.inl rfl⟩
    cases old.1 with
    | boundary e _ =>
      change (signal a).crossing=true ∨ (signal b).crossing=true at e
      simp [offL,offR] at e
    | suspended h =>
      change Ready _ (segmentOf (layout w d) arc.saved.rows) arc.saved record before at h
      rw [←aligned]
      cases h with
      | @ordinary z' n _ _ loaded _ =>
        have valid : (match numericToken arc.saved with
          | .numeric m c _ => Marks m (row (segmentOf (layout w d) arc.saved.rows))
              (test patch z.source.heap a.redExit b.blueExit) c
          | .gap .. => False) := marks_of_cache cache arc prior clean
        rw [←same] at valid loaded ⊢
        exact .cached loaded valid
      | @joined _ _ _ _ _ eq mounted =>
        have cost := (Junction.transported same.symm mounted.live
          (segmentOf (layout w d) arc.saved.rows)).2.1
        rw [←same,cost]
        exact .intact (.joined eq (mounted.carry same.symm))

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
