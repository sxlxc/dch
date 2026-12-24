module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartSwitches

/-! Install search exits and clipped-row fingers. The initial station
is read from the first port. Charge a complete pass for producing the
scan rows and one for selecting the clipped suffix above the first key. -/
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

open Stations Catalog
variable {src : List Physical.Cell} {U : Finset Point} {idx : Seeds} {sel : Point → ℕ}
  {z : Point} {x y : Physical.Cell}

local notation "sites_" => Seeding.Prepared.front (Archive.view (Stage.arc w))
local notation "ks_" => Catalog.input (sites_)
local notation "len_" => List.length (Sites.records (sites_))
local notation "fs_" => Catalog.Tables.fixed (Stage.tabs w)
local notation "rs_" => Stage.records w

def stationBook (w : Stage I d) := link (seeds w).ret d (switches w).ret w.records
def first (ps : List EndPort) := (ps.head?.map Stations.address).getD 0

def suffix (w : Stage I d) := (clipped w.arc.plan.left).filter
  (fun q => decide (w.arc.low.point.1≤q.1))

def clear : GuideFields := ⟨fun _ => (0,0),fun _ => 0⟩

def guides (w : Stage I d) : TimeM ℕ GuideFields := do
  TimeM.tick (28*(w.arc.view.front.records.length+1)+12*(clipped w.arc.plan.left).length+10)
  clear.write (stationBook w).ret (first (switches w).ret) w.arc.view.front.scanRows (suffix w)

theorem suffix_mem (w : Stage I d) (q : Point) :
    q∈suffix w ↔ q∈clipped w.arc.plan.left ∧ w.arc.low.point.1≤q.1 := by
  rw [suffix,List.mem_filter,decide_eq_true_eq]

theorem first_key (ok : w.Valid) :
    first (switches w).ret=(names w).atSite (.equality w.arc.low) := by
  rw [switch_args ok]
  rfl

theorem guide (ok : w.Valid) (gp : GeneralPosition I.points) (ex : exclusive I) :
    let out := guides w
    out.ret.exits.Valid (names w) (sites_) ∧ Pinned (sites_) (names w) out.ret.pins ∧
    out.time≤78*len_+34*(clipped w.arc.plan.left).length+83 := by
  have line := (linked_stations ok gp ex).1
  have uniq := names_unique ok.housed gp ex
  have clip : clipped w.arc.plan.left=UpperChain (discretize V w.arc.plan.left.out.cuts.toFinset) :=
    ok.initial.correct.first.clipped
  have sort : sortedView (clipped w.arc.plan.left) := clip.symm ▸ upperChain_increasing _
  have sorted : sortedView (suffix w) := List.Pairwise.filter _ sort
  have lo : ∀q∈suffix w,w.arc.low.point.1≤q.1 := fun q m => ((suffix_mem w q).mp m).2
  obtain ⟨done,bill⟩ := GuideFields.written clear (ps:=suffix w) line uniq sorted lo
  simp only [guides,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,first_key ok,stationBook]
  refine ⟨done.exits,?_,?_⟩
  · intro q m range _
    apply done.links
    refine (suffix_mem _ _).mpr ⟨?_,range.1⟩
    rwa [clip,mem_upperChain,upperVertices,discretize_exact]
  · have count : (suffix w).length≤(clipped w.arc.plan.left).length := List.length_filter_le ..
    omega

end Install

end Startup

end DCH.Merger.Physical.PaperReplace
