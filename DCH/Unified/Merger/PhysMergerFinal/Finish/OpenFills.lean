module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenDestination
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceFills
import Mathlib.Tactic

/-! The enlarged replacement interval contains the original repair range, including both of its endpoints. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 220000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

set_option maxRecDepth 16384
namespace Block
open DisjointCoreCreate Relabel
open ArchiveNames
open Assemble
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {ctx : Context q} {c : Records q ctx} {x : Data} {w : SpineBack.Window}
  {ids : List ℕ} {g t : Heap} {pre post : Bool → List SiteData} {rim : List Loc}

open GraphRows
variable {a' : Body q c} {name : Name}


variable {us left right vs leading trailing : List SiteData} {l r' : Bool}

open SpineCore.Init EnclosedSpan Border.Sequence Set
namespace Expanded

local notation "present" => a'.movingData us vs rim
local notation "grouped" => expandedSlice q us leading trailing vs

variable (exp : Expanded q ctx us left right vs l r')
  (rows : ctx.rows = leading ++ revised q ++ trailing)
  (input : PathInputs q ctx us vs leading trailing)
  (proofs : Booked D k q ctx)
  (sn : Provisional a' D (a'.movingData us vs rim) name)

include exp rows input proofs sn

theorem fills
    (fill : Fuse.AlignedFill q (us ++ left) (right ++ vs) l r' leading trailing)
    (ord : spine present = (grouped).full) :
    Fills q present (grouped).mid := by
  obtain ⟨_,logic⟩ := exp.graph rows input proofs sn
  obtain ⟨_,_,prior⟩ := job.post.slab
  filter_upwards [q.selected.passages,models prior.logical,models_before logic,
    CutList.edit_stationary_iff proofs.edit,fill] with t runs oldM newM fixed data
  obtain ⟨first,d,sp⟩ := runs
  obtain ⟨_,⟨m⟩⟩ := Boundary.traced d
  have same := (fixed (!b)).mpr rfl
  obtain ⟨plan⟩ := EnclosedSpan.Plan.exists first d oldM same exp.outside.cut m
  obtain ⟨piece⟩ := plan.choices
  obtain ⟨west,east,al⟩ := data first d sp _ m plan piece
  obtain ⟨lo,hi⟩ := exp.streams (g:=a'.join.t.heap) (rim:=rim) a'.alloc
  obtain ⟨loX,hiX,original,replacement⟩ := plan.exchange exp.outside oldM same q piece proofs.edit proofs.search proofs.clean
    west east al newM
    (by intro z mz;rw [lo];exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_append_left _ mz)))
    (by intro z mz;rw [hi,rows];exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_append_left _ mz)))
  have ne : job.rows.map Prod.snd ≠ [] := by
    rw [←first.pass.frontRows]
    simp [List.ne_nil_of_length_pos first.pass.ctx.nonempty]
  obtain ⟨r₀,rest,vsTile⟩ := Border.Sequence.split original
  obtain ⟨l₀,usTile,center⟩ := Border.Sequence.split rest
  have tile := old_interval first.pass.ctx.toSlab first.pass.frontRows oldM same
  obtain ⟨rfl,rfl⟩ := same_end tile center ne
  have low := (retile usTile (fun z m => oldM.shape.order.width z (by simp [exp.outside.cut,m]))).range.1
  have high := (retile vsTile (fun z m => oldM.shape.order.width z (by simp [exp.outside.cut,m]))).range.1
  have width := first.pass.ctx.fr.width
  refine ⟨first,⟨d⟩,fun p hit => cover replacement (lt_of_le_of_lt low (width.trans_le high))
    (fun z m => newM.shape.order.width z ?_) p ⟨low.trans hit.1, hit.2.trans high⟩⟩
  rw [ord]
  exact List.mem_append_right _ (List.mem_append_left _ m)

end Expanded
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
