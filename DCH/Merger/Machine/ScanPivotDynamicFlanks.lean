module

public import DCH.Merger.Machine.ScanPivotDynamicWing
public import DCH.Merger.Machine.ScanPivotDynamicExtend
public import DCH.Merger.Machine.ScanPivotDynamicStartGap
import Mathlib.Tactic

/-! The two old archive ends expose their single open trees and hand the complete outward books to the two anchor calls. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open Ordinary Dynamic
variable {S T : Finset Point} {G : Finset Shortcut}
  {heap : Storage} {xs : List ℕ} {table : CandidateTable S}
  {book : List Descriptor} {k : ℕ}
  {e f : EdgeEquality S T G} {a : PointCertificate S T G}
  {sides : HeldSites table (.equality e) (.equality f)}

theorem Checked.last {front : HeldSites table (.equality e) (.selected a)}
    {arc : Archived table (.selected a) (.equality f)}
    (old : Checked heap xs sides book k) (hit : sides.LastOpen front arc) :
    ∃pre z n,Checked heap xs front pre n ∧ book=pre++[.ordinary z] ∧
      items z.tree=(segmentOf xs arc.saved.rows).map Ptr.cell ∧
      n+Dynamic.bank z.tree≤k := by
  obtain ⟨prior,rfl,rows⟩ := hit
  unfold Checked at old
  rw [Exchange.stored_append] at old
  obtain ⟨pre,_,n,_,valid,rest,rfl,rfl⟩ := old.detach
  cases rest.stored with
  | cons root tail =>
    cases tail
    obtain ⟨z,rfl,seq,fee⟩ := root.open_tree (.inr rfl)
    change items z.tree=(segmentOf xs prior.saved.rows).map Ptr.cell at seq
    rw [rows] at seq
    exact ⟨_,_,_,valid,rfl,seq,by omega⟩

theorem Checked.first {back : HeldSites table (.selected a) (.equality f)}
    {arc : Archived table (.equality e) (.selected a)}
    (old : Checked heap xs sides book k) (hit : sides.FirstOpen back arc) :
    ∃z post n,Checked heap xs back post n ∧ book=.ordinary z::post ∧
      items z.tree=(segmentOf xs arc.saved.rows).map Ptr.cell ∧
      Dynamic.bank z.tree+n≤k := by
  obtain ⟨prior,rfl,rows⟩ := hit
  obtain ⟨held,tags⟩ := old
  cases held with
  | cons root tail =>
    obtain ⟨z,rfl,seq,fee⟩ := root.open_tree (.inl rfl)
    change items z.tree=(segmentOf xs prior.saved.rows).map Ptr.cell at seq
    rw [rows] at seq
    cases tags with
    | cons _ ok => exact ⟨_,_,_,⟨tail,ok⟩,rfl,seq,by omega⟩


end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
