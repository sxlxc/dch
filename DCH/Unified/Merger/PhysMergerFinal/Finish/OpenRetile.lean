module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSequence
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenExchange
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceClosed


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
set_option maxRecDepth 4096
set_option maxHeartbeats 180000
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
open DisjointCoreCreate Relabel Assemble
open EnclosedSpan

variable {M : ℕ} {r₀ : Frame (A (3072+M))} {q : Routed r₀ y events div initial final s a elapsed work}
  {ctx : Context q} {c : Records q ctx} {ids : List ℕ} {rim : List Loc} {g k : Heap}
  {us vs left right : List SiteData} {l r : Bool}

open Border.Sequence
variable {leading trailing : List SiteData}


open SpineCore.Init
namespace Expanded
variable (exp : Expanded q ctx us left right vs l r) (rows : ctx.rows = leading ++ revised q ++ trailing)
local notation "outData" => result q c ids g (Outlook.side us) (Outlook.side vs) rim
local notation "seqs" => expandedSlice q us leading trailing vs

include exp

theorem buffered (edit : PerturbedEdit I K b p xs J G flip) : BufferedFaces job left right := by
  obtain ⟨_,_,old⟩ := job.post.slab
  filter_upwards [exp.built,SpineBack.models old.logical,CutList.edit_stationary_iff edit]
    with τ src model same e fit
  obtain ⟨f,_,_,_,_,_,_,_,west,east,_⟩ := src
  have fixed := (same (!b)).mpr rfl
  have one := old_interval e fit model fixed
  have two := old_interval f.pass.ctx.toSlab f.pass.frontRows model fixed
  have ne : job.rows.map Prod.snd ≠ [] := by
    rw [←fit]
    simp [List.ne_nil_of_length_pos e.nonempty]
  obtain ⟨l₁,r₁⟩ := Border.Sequence.same_end one two ne
  rw [l₁,r₁]
  constructor
  · intro mt
    apply le_of_not_gt
    intro lt
    have hit := west.trans (Boundary.west_eq.mpr lt)
    have h := exp.outside.low
    simp [hit,mt] at h
  intro mt
  apply le_of_not_gt
  intro lt
  have hit := east.trans (Boundary.east_eq.mpr lt)
  have h := exp.outside.high
  simp [hit,mt] at h

include rows

variable {name : Name}
theorem saved (old : Boundaries job.x) (edit : PerturbedEdit I K b p xs J G flip)
    (alloc : Alloc q c k ids) (logic : BareLogical outData J G name) :
    SavedColumns q outData us vs := by
  obtain ⟨_,model⟩ := (models_before logic).exists
  have sub : (seqs).full ⊆ spine outData := by
    intro z mz
    have serial := exp.serial (g:=g) (rim:=rim) rows old edit alloc z.polarity
    have hit : z ∈ (spine outData).filter (fun y => y.polarity == z.polarity) := by
      rw [model.shape.streams,serial]
      exact List.mem_filter.mpr ⟨mz,by simp⟩
    exact (List.mem_filter.mp hit).1
  apply save_extended (ps:=left) (qs:=right) job edit
    (by simpa only [List.append_assoc] using exp.outside.cut) logic (relabel q) _ (exp.buffered edit)
  intro z mz
  apply sub
  rcases List.mem_append.mp mz with l|r
  · exact List.mem_append_left _ (List.mem_map_of_mem l)
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem r))

theorem order (old : Boundaries job.x) (edit : PerturbedEdit I K b p xs J G flip)
    (search : Start.Bridge.Searches job events div)
    (alloc : Alloc q c k ids) (logic : BareLogical outData J G name)
    (fill : Fuse.AlignedFill q (us ++ left) (right ++ vs) l r leading trailing) :
    spine outData = (seqs).full := by
  have kept := exp.saved rows old edit alloc logic
  obtain ⟨_,_,prior⟩ := job.post.slab
  obtain ⟨t,⟨first,d,sp⟩,oldM,newM,fixed,data,eq⟩ :=
    (q.selected.passages.and ((models prior.logical).and ((models_before logic).and
      ((CutList.edit_stationary_iff edit).and (fill.and kept))))).exists

  obtain ⟨_,⟨m⟩⟩ := Boundary.traced d
  have same := (fixed (!b)).mpr rfl
  obtain ⟨plan⟩ := EnclosedSpan.Plan.exists first d oldM same exp.outside.cut m
  obtain ⟨piece⟩ := plan.choices
  obtain ⟨west,east,al⟩ := data first d sp _ m plan piece
  obtain ⟨lo,hi⟩ := exp.streams (g:=g) (rim:=rim) alloc
  obtain ⟨_,_,original,replacement⟩ := plan.exchange exp.outside oldM same q piece edit search old
    west east al newM
    (by intro z mz;rw [lo];exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_append_left _ mz)))
    (by intro z mz;rw [hi,rows];exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_append_left _ mz)))
  have ne : left ++ job.rows.map Prod.snd ++ right ≠ [] := by
    have h₀ : job.rows.map Prod.snd ≠ [] := by
      rw [←first.pass.frontRows]
      simp [List.ne_nil_of_length_pos first.pass.ctx.nonempty]
    simp at h₀
    simp [h₀]
  exact order_of_replacement oldM newM (by simpa only [List.append_assoc] using exp.outside.cut)
    ne original replacement eq (fun d => List.Perm.of_eq (exp.serial rows old edit alloc d))

end Expanded
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
