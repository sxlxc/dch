module

public import DCH.Merger.Machine.StationRun
public import DCH.Merger.Machine.ReplacePortCall
import Mathlib.Tactic

/-! Use one station name per selected row or directional face. The stored column on a face separates that address from every idle selected guard. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Historical GuardIndex Cslib.Algorithms.Lean
open scoped Classical


namespace Stations

variable {book out : StationStore} {i j k : ℕ}

open Overlay
variable {S T V : Finset Point} {G H : Finset Shortcut} {tab : CandidateTable S}
  {a b c : SiteEnd S T G} {site : Sites tab a b} {v : StationSeed}
  {x y : SiteKey} {ks : List SiteKey}

variable {n n' : Names} {pre tail : List SiteKey} {vs : List Stamp}

open CertificateEventDelta LostEquality Publish
variable {I : Inputs} {d : Bool} {img : SourceImage I}
  {t : CandidateTable S} {l r : SiteEnd S (I.side d).toFinset G} {w : Sites t l r}
  {start : ℕ} {rows : List SiteRow} {selected : Point → ℕ} {owners : Point → OwnerPair}
  {faces : Point → EndRow}

def directory (d : Bool) (selected : Point → ℕ) (owners : Point → OwnerPair) (faces : Point → EndRow) :
    Names := ⟨guardOf d selected owners,publicEvent owners,faces⟩

theorem names_unique (house : Housed img d w start rows selected owners faces)
    (gp : GeneralPosition I.points) (ex : exclusive I) :
    ((keys w).map (directory d selected owners faces).id).Nodup := by
  have source := house.source
  subst S
  obtain ⟨_,ready⟩ := house.links.ready
  have found : Recorded I w := recorded ready.legal gp ex house.cuts house.inner
  have data := house.registry
  have apart (c : PointCertificate (I.side (!d)).toFinset (I.side d).toFinset G)
      (e : EdgeEquality (I.side (!d)).toFinset (I.side d).toFinset G)
      (mc : SiteEnd.selected c∈l::w.records) (me : SiteEnd.equality e∈l::w.records) :
      selected c.origin≠(faces e.point).addr := by
    have zero : read img.heap (selected c.origin) 0=some .nil := data.idle _ (found.register mc)
    obtain ⟨_,_,val,_⟩ := (data.stored e.point (found e me)).column
    intro eq
    rw [eq] at zero
    have := Option.some.inj (zero.symm.trans val)
    contradiction
  change List.Pairwise (· ≠ ·) _
  rw [keys,List.map_map,List.pairwise_map]
  apply w.sorted_entries.imp_of_mem
  intro a b ma mb ord eq
  cases a with
  | selected c =>
    cases b with
    | selected b =>
      have same : (Sum.inl c.origin : SiteKey)=.inl b.origin :=
        data.unique _ (found.register ma) _ (found.register mb) eq
      exact ord.1.ne (congrArg Prod.fst (Sum.inl.inj same))
    | equality e => exact apart c e ma mb eq
  | equality e =>
    cases b with
    | selected c => exact apart c e mb ma eq.symm
    | equality f =>
      have same : (faces e.point).column=(faces f.point).column :=
        Column.unique (data.stored _ (found _ ma)).column (data.stored _ (found _ mb)).column eq
      rw [data.cols,data.cols] at same
      exact ord.1.ne same

theorem selected_unique (house : Housed img d w start rows selected owners faces) :
    ((UpperChain S).map selected).Nodup := by
  change List.Pairwise (· ≠ ·) _
  rw [List.pairwise_map]
  apply (upperChain_increasing S).imp_of_mem
  intro p q mp mq lt eq
  have mem (x : Point) (m : x∈UpperChain S) : registered I d (.inl x) := by
    change x∈(I.side (!d)).toFinset
    rw [←house.source]
    exact upperVertices_subset _ (mem_upperChain.mp m)
  have same := house.registry.unique _ (mem p mp) _ (mem q mq) eq
  exact lt.ne (congrArg Prod.fst (Sum.inl.inj same))

end Stations

end DCH.Merger.Physical.PaperReplace
