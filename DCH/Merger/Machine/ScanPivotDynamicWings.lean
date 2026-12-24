module

public import DCH.Merger.Machine.ScanPivotDynamicDocked
import Mathlib.Tactic

/-! The two archived openings selected by LastOpen and FirstOpen are the actual last and first ordinary roots of their respective books. Expose them without inspecting their prefixes or tails. -/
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

open Exchange
variable {table : CandidateTable S} {rs ts : List (Exchange.Record table T G)}
  {book : List Descriptor} {k u : ℕ}

variable {e f : EdgeEquality S T G} {a : PointCertificate S T G}
  {sides : HeldSites table (.equality e) (.equality f)}

def Book (heap : Storage) (xs : List ℕ) {p q : SiteEnd S T G} (sites : HeldSites table p q)
    (book : List Descriptor) (k : ℕ) :=
  Anchored heap xs table (Exchange.stored sites) book k

theorem Book.last {front : HeldSites table (.equality e) (.selected a)}
    {arc : Archived table (.selected a) (.equality f)}
    (old : Book heap xs sides book k) (hit : sides.LastOpen front arc) :
    ∃pre z n,Book heap xs front pre n ∧ book=pre++[.ordinary z] ∧
      items z.tree=(segmentOf xs arc.saved.rows).map Ptr.cell ∧
      n+Dynamic.bank z.tree≤k := by
  obtain ⟨prior,rfl,rows⟩ := hit
  unfold Book at old
  rw [Exchange.stored_append] at old
  obtain ⟨pre,_,n,_,valid,rest,rfl,rfl⟩ := old.separate
  cases rest with
  | cons root tail =>
    cases tail
    obtain ⟨z,rfl,seq,fee⟩ := root.open_tree (.inr rfl)
    change items z.tree=(segmentOf xs prior.saved.rows).map Ptr.cell at seq
    rw [rows] at seq
    exact ⟨_,_,_,valid,rfl,seq,by omega⟩

theorem Book.first {back : HeldSites table (.selected a) (.equality f)}
    {arc : Archived table (.equality e) (.selected a)}
    (old : Book heap xs sides book k) (hit : sides.FirstOpen back arc) :
    ∃z post n,Book heap xs back post n ∧ book=.ordinary z::post ∧
      items z.tree=(segmentOf xs arc.saved.rows).map Ptr.cell ∧
      Dynamic.bank z.tree+n≤k := by
  obtain ⟨prior,rfl,rows⟩ := hit
  cases old with
  | cons root tail =>
    obtain ⟨z,rfl,seq,fee⟩ := root.open_tree (.inl rfl)
    change items z.tree=(segmentOf xs prior.saved.rows).map Ptr.cell at seq
    rw [rows] at seq
    exact ⟨_,_,_,tail,rfl,seq,by omega⟩

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
