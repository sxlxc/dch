module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PortTested
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceSchedule
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveWalk
public import DCH.Unified.Merger.PhysMergerFinal.Border.SpineRetile
import Mathlib.Tactic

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
set_option maxRecDepth 16384
set_option maxHeartbeats 800000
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

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open TieBookWrapper (bit)
open SpineCore.Init SpineCore.Init.Cross

def FaceFlags (_q : Routed r y events div initial final s a elapsed work) (l u : Bool) :=
  ∀ᶠ τ in levels, ∀ first : First a (middle r) elapsed τ,
    Passage first s y events div initial final work →
    Boundary.west first.pass.ctx.w = l ∧ Boundary.east first.pass.ctx.w = u

structure Moving (q : Routed r y events div initial final s a elapsed work) (l u : Bool) : Prop where
  active : (l || u) = true
  flags : FaceFlags q l u
  west : Tested q false l
  east : Tested q true u

variable {l v : Bool}

theorem Tested.unique {q : Routed r y events div initial final s a elapsed work} {d : Bool}
    (one : Tested q d l) (two : Tested q d v) : l = v := by
  obtain ⟨a,x,_,left⟩ := one
  obtain ⟨b,y,_,right⟩ := two
  obtain rfl := deterministic x y
  have eq := left.symm.trans right
  cases l <;> cases v <;> first | rfl | norm_num [bit] at eq

theorem Routed.flags (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) :
    ∃ left right, Tested q false left ∧ Tested q true right ∧ FaceFlags q left right := by
  have test : ∀ᶠ τ in levels, ∀ first : First a (middle r) elapsed τ,
      Passage first s y events div initial final work →
      Tested q false (Boundary.west first.pass.ctx.w) ∧
      Tested q true (Boundary.east first.pass.ctx.w) := by
    filter_upwards [job.post.links,TieBookWrapper.padded edit.pivot.2.2.1 K,
      CutList.edit_stationary_iff edit] with τ prior pad same first d
    obtain ⟨_,geo,_⟩ := prior
    exact q.tests actual edit d first.pass.frontRows pad geo ((same (!b)).mpr rfl)
  obtain ⟨_,decide_,first,d,_⟩ := (test.and q.selected.passages).exists
  obtain ⟨west,east⟩ := decide_ first d
  exact ⟨_,_,west,east,test.mono fun _ each f d =>
    ⟨(each f d).1.unique west,(each f d).2.unique east⟩⟩

theorem FaceFlags.closed {q : Routed r y events div initial final s a elapsed work}
    (flags : FaceFlags q false false) (edit : PerturbedEdit I K b p xs J G flip) :
    ClosedFaces job := by
  obtain ⟨_,_,old⟩ := job.post.slab
  filter_upwards [q.selected.passages,flags,SpineBack.models old.logical,
    CutList.edit_stationary_iff edit] with τ runs test model same e rows
  obtain ⟨f,d,_⟩ := runs
  obtain ⟨west,east⟩ := test f d
  have fixed := (same (!b)).mpr rfl
  have left := old_interval e rows model fixed
  have right := old_interval f.pass.ctx.toSlab f.pass.frontRows model fixed
  have ne : job.rows.map Prod.snd ≠ [] := by
    rw [←rows]
    simp [List.ne_nil_of_length_pos e.nonempty]
  obtain ⟨l,r⟩ := Border.Sequence.same_end left right ne
  rw [l,r]
  exact ⟨le_of_not_gt (mt Boundary.west_eq.mpr (Bool.eq_false_iff.mp west)),
    le_of_not_gt (mt Boundary.east_eq.mpr (Bool.eq_false_iff.mp east))⟩

end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
