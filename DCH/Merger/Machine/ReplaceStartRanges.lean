module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartStage
public import DCH.Merger.Machine.ReplaceForwardCall

/-! Initialize the two indexed extent tapes and the incidence fields at
their endpoints directly from the initial shortcut scans. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Exchange Seeding Cslib.Algorithms.Lean
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Startup

variable {G K : Finset Shortcut} {tab : CandidateTable (I.side (!d)).toFinset}
  {other : CandidateTable (I.side d).toFinset}
  {a b : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {s : Sites tab a b} {r : Opposite (K:=K) other s.bands}
local notation "N" => I.left.length+I.right.length

open Source

open CreateShortcuts ClipAccess
namespace Install
variable {A B : List Point} {ha : A=UpperChain A.toFinset} {b : Directional A B ha}
  {xs : List Physical.Cell}

def guards (ks : List Shortcut) : TimeM ℕ CutStore := do
  let g ← buildCuts ks
  let h ← buildIncidences g
  pure ⟨g,h⟩

theorem ranges (run : b.Runs) (hb : B=UpperChain B.toFinset) :
    Extents B.toFinset b.out.cuts.toFinset (buildCuts b.out.cuts).ret := by
  have src : ∃ G : List ColumnBand, b.out.cuts=(MarkerGap.scan G B).1 := by
    have done := run.start
    cases res : initializeSelected A B with
    | mk op k =>
      cases op with
      | none => simp [initialReal,res] at done
      | some W =>
        simp only [initialReal,res,Option.some.injEq] at done
        exact ⟨(selectBands (realBands A B) W).1,done ▸ rfl⟩
  obtain ⟨G,eq⟩ := src
  have sorted : B.Pairwise (fun a u => a.1 < u.1) := hb.symm ▸ upperChain_increasing _
  obtain ⟨ends,ord⟩ := scan_cut_endpoints G B sorted
  rw [←eq] at ends ord
  rw [(buildCuts_cost _).1]
  refine ⟨List.pairwise_map.mpr ord,?_,?_⟩
  · intro k
    simp [CutGuard.fromVertices]
  · intro g m
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp m
    obtain ⟨l,r⟩ := ends k hk
    exact k.extent_of_vertices (mem_upperChain.mp (hb ▸ l)) (mem_upperChain.mp (hb ▸ r))

theorem guard_setup (run : b.Runs) (ok : b.Correct) (hb : B=UpperChain B.toFinset) :
    let t := guards b.out.cuts
    t.ret.Rep B.toFinset b.out.cuts.toFinset ∧ t.time≤25*B.length+2 := by
  have idx := ranges run hb
  obtain ⟨hits,cost⟩ := buildIncidences_correct _ idx.order
  refine ⟨⟨fun k m => (ok.active k (List.mem_toFinset.mp m)).1,idx,hits⟩,?_⟩
  simp only [guards,TimeM.time_bind,TimeM.time_pure]
  rw [cost,(buildCuts_cost _).2,(buildCuts_cost _).1,List.length_map]
  have count := ok.count
  omega

end Install

end Startup

end DCH.Merger.Physical.PaperReplace
