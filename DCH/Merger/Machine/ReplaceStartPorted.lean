module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartLanes

/-! The initial forward and reverse archives now have the exact
labels and contact slots required by the local repair routines. -/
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

variable {w : Stage I d}

open Stations
namespace Lanes
variable {v : Lanes I d}

def indexed (v : Lanes I d) (w : Stage I d) :
    IndexedArchive (Overlay.storedRows _ (w.legal.side_canonical (!d)))
      (Overlay.storedRows _ (w.legal.side_canonical d)) w.arc.plan.right.out.cuts.toFinset :=
  ⟨w.arc.plan.left.out.cuts.toFinset,.equality w.arc.low,.equality w.arc.high,
    w.arc.view.front,w.arc.view.back,v.main.store.ranges,v.main.store.edge,w.rows,w.pairs,w.faces⟩

theorem Valid.paired (z : v.Valid w) (ok : w.Valid) :
    (v.indexed w).PairedRep (d:=d) v.back.store w.image w.first w.selected := by
  have rep := ok.initial.index
  obtain ⟨active,idx,edges⟩ := z.main.guard
  exact ⟨⟨ok.housed,active,ok.initial.correct.first.disjoint,idx,edges,rep.forward⟩,
    z.back.guard,rep.reverseCuts,rep.reverse,rep.crossings,rep.accounted⟩

theorem Valid.ported (z : v.Valid w) (ok : w.Valid) :
    (v.indexed w).Ported (d:=d) v.back.store w.image w.first w.selected
      v.main.labels v.back.labels v.back.ports v.back.tape :=
  ⟨⟨z.paired ok,z.main.fields,z.back.fields⟩,z.back.origin,z.back.index⟩

end Lanes

end Install

end Startup

end DCH.Merger.Physical.PaperReplace
