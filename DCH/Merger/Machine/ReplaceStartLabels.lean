module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartRanges
public import DCH.Merger.Machine.SourceFaceBatch

/-! Tag the original and clipped tapes in two monotone passes. Insert
the resulting labels directly at the source edges in one further pass. -/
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

variable {heap : Storage} {root : ℕ} {ps : List Point} {U : Finset Point}

structure Markings where
  names : List EdgeNames
  slots : SourceFace.Slots

def labelPorts (heap : Storage) (root : ℕ) (xs : List Physical.Cell) (ps : List Point) :
    TimeM ℕ Markings := do
  let fields ← labelView xs ps
  TimeM.tick (18*ps.length+8*xs.length+1)
  let out ← stamp heap root SourceFace.empty (ps.zip fields)
  pure ⟨fields,out⟩

theorem marked (path : Thread heap root xs) (points : xs.map Physical.Cell.point=UpperChain U)
    (clip : ps=UpperChain (discretize U G)) :
    let call := labelPorts heap root xs ps
    (∃get,Tags xs ps call.ret.names get) ∧ PortIndex xs U G call.ret.slots ∧
      call.time≤16*xs.length+126*ps.length+3 := by
  have sort : sortedView ps := clip.symm ▸ upperChain_increasing _
  obtain ⟨stored,cost⟩ := labelView_exact xs ps (source_order points) sort
  obtain ⟨get,spec⟩ := ClipAccess.tags sort stored
  have back := spec.matchesAt
  rw [clip] at back
  obtain ⟨result,time⟩ := newPorts_spec path points back
  rw [←clip] at result time
  refine ⟨⟨get,spec⟩,?_⟩
  simp only [labelPorts,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_pure,
    TimeM.time_tick,←spec.fields,stamp_exact]
  refine ⟨result,?_⟩
  unfold newPorts at time
  omega

theorem clip_size (run : b.Runs) (hb : B=UpperChain B.toFinset) :
    (applyVertexCuts b.out.cuts B).1.length≤B.length := by
  have ord := (ranges run hb).order
  rw [ShortcutGuardScan.Ordered,(buildCuts_cost _).1,List.pairwise_map] at ord
  exact (applyVertexCuts_spec _ _ ord (hb.symm ▸ upperChain_increasing _)).1.length_le

end Install

end Startup

end DCH.Merger.Physical.PaperReplace
