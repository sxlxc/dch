module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartAccess

/-! Obtain both source tapes from the very same shell threads that
supply the handle list and the facing edges. -/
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

def ledger (w : Stage I d) (dir : Bool) := headers w.layout.l w.layout.r dir

theorem path (ok : w.Valid) (dir : Bool) :
    Thread w.res.state.heap (ledger w dir) (w.layout.source dir) ∧
    (w.layout.source dir).map Physical.Cell.point=I.side dir ∧
    ((w.layout.source dir).map Physical.Cell.addr).Nodup := by
  have src := ok.source.source.base.primary
  obtain ⟨_,ready⟩ := src.ready
  have sep := ready.shells
  rw [Alignment.addresses,List.map_append,List.nodup_append] at sep
  refine ⟨?_,src.points dir,?_⟩
  · cases dir
    · exact ready.roots.leftSource
    · exact ready.roots.rightSource
  · cases dir
    · exact sep.1
    · exact sep.2.1

structure Lanes (I : Inputs) (d : Bool) where
  main : Access (I.side d)
  back : Access (I.side (!d))

namespace Lanes
variable {v : Lanes I d}

def time (w : Stage I d) :=
  Access.work w.arc.plan.left w.res.state.heap (ledger w d) (w.layout.source d)+
  Access.work w.arc.plan.right w.res.state.heap (ledger w (!d)) (w.layout.source (!d))

structure Runs (v : Lanes I d) (w : Stage I d) : Prop where
  main : v.main.Runs w.arc.plan.left w.res.state.heap (ledger w d) (w.layout.source d)
  back : v.back.Runs w.arc.plan.right w.res.state.heap (ledger w (!d)) (w.layout.source (!d))

structure Valid (v : Lanes I d) (w : Stage I d) : Prop where
  main : v.main.Valid w.arc.plan.left (w.layout.source d)
  back : v.back.Valid w.arc.plan.right (w.layout.source (!d))
  cost : time w ≤ 187*(N)+12

theorem create (run : w.Runs) (ok : w.Valid) : ∃v : Lanes I d,v.Runs w ∧ v.Valid w := by
  obtain ⟨m,a,_⟩ := path ok d
  obtain ⟨n,b,_⟩ := path ok (!d)
  obtain ⟨⟨x,xr,xv⟩,xt⟩ := Access.create run.geometric.first ok.initial.correct.first
    (w.legal.side_canonical d) m a
  obtain ⟨⟨y,yr,yv⟩,yt⟩ := Access.create run.geometric.second ok.initial.correct.second
    (w.legal.side_canonical (!d)) n b
  have sum : (I.side d).length+(I.side (!d)).length=N := by
    cases d
    · rfl
    · exact Nat.add_comm _ _
  refine ⟨⟨x,y⟩,⟨xr,yr⟩,xv,yv,?_⟩
  unfold time
  omega

end Lanes

end Install

end Startup

end DCH.Merger.Physical.PaperReplace
