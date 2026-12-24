module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAccessible
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenLimit
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPlanned
import Mathlib.Tactic

/-! Identify both old cells through the old spine address sequences in the saved register bank. -/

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


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
set_option maxRecDepth 16384
namespace EnclosedSpan
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}

open GuardIndex Reestablish
variable {read : GuardAccess}
  {m : Second.Margin first.pass.ctx.toSlab (Reverse.bands first) d.result.op read}
  {left right : List SiteData} {stock : Bool → List SiteData} {ll rr : Bool}
  (cut : Outlook.Expanded job stock us left right vs ll rr)
  (plan : Plan d (us ++ left) (right ++ vs) m)

open Launch (oldOuter)
local notation "priorCols" => Axis.columns τ (painted τ I K) job.x
local notation "slabLeft" => first.pass.ctx.w.faces.p.point
local notation "slabRight" => first.pass.ctx.w.faces.q.point
local notation "chain" => UpperChain (discretize (oldInner job τ) (job.x.family τ (!b)))
local notation "count" => DCH.Merger.closedColumns
local notation "lowCell" => LowSlot τ (oldInner job τ) (job.x.family τ (!b))
  (storedRows (UpperChain (oldOuter job τ)) rfl) (Reverse.table job τ) slabLeft plan.wing.pre
local notation "highCell" => HighSlot τ (oldInner job τ) (job.x.family τ (!b))
  (storedRows (UpperChain (oldOuter job τ)) rfl) (Reverse.table job τ) slabRight plan.wing.post

variable (model : Cross.Model τ (painted τ I K) I job.x (Axis.columns τ (painted τ I K) job.x))
  (fixed : (painted τ I K).side (!b) = (painted τ J G).side (!b))

local notation "endpoint" => Second.endpoints first.pass.ctx.toSlab (Reverse.bands first)
local notation "bands" => SiteBand.fuse (Reverse.bands first)



open Block Assemble
variable {r₀ : Block.Frame (3+N)}
  (q : Routed r₀ y events div initial final s a elapsed work)
  {leading trailing : List SiteData}
  {x : Data} {v : Columns}
  {first_ : First a (Finish.middle r₀) elapsed τ}
  {d_ : Passage first_ s y events div initial final work}
  {m_ : Second.Margin first_.pass.ctx.toSlab (Reverse.bands first_) d_.result.op read}

theorem initial_closed (plan : Plan d_ (us ++ left) (right ++ vs) m_) (piece : plan.Batch)
    (edit : PerturbedEdit I K b p xs J G flip) (search : Start.Bridge.Searches job events div)
    (old : Boundaries job.x) (off : Boundary.west first_.pass.ctx.w = false)
    (al : Fuse.AlignedPieces leading trailing piece) :
    ∀ z ∈ ((leading ++ q.pass.result.fresh.map Prod.snd ++ trailing).map (Incident.site (relabel q))).head?, z.polarity = !b := by
  have west := le_of_not_gt (mt Boundary.west_eq.mpr (by rw [off];decide))
  let hist := (Reverse.history first_).repaired
  have head := Western.first_outward first_.pass.ctx.fr first_.pass.ctx.w.faces.right
    west d_.result.op (SiteBand.fuse_correct hist.tiling hist.geometry.roofSite)
  have head : (q.pass.result.fresh.map Prod.fst).head? = some false :=
    (congrArg List.head? (EnclosedSpan.weaves q d_ edit search old).1).trans head
  intro z m
  have label := labelled q.pass edit old
  rw [al.west.1 off,List.nil_append] at m
  cases eq : q.pass.result.fresh with
  | nil => rw [eq] at head;contradiction
  | cons y ys =>
    rw [eq] at head m
    have bit : y.1 = false := Option.some.inj head
    specialize label y (by simp [eq])
    rw [bit] at label
    cases Option.some.inj m
    exact label

theorem initial_open (plan : Plan d_ (us ++ left) (right ++ vs) m_) (piece : plan.Batch)
    (edit : PerturbedEdit I K b p xs J G flip)
    (search : Start.Bridge.Searches job events div) (old : Boundaries job.x)
    (onL : Boundary.west first_.pass.ctx.w = true)
    (al : Fuse.AlignedPieces leading trailing piece)
    (now : Cross.Model τ (painted τ J G) J x v)
    (hi : ∀ z ∈ leading ++ revised q ++ trailing, Incident.site (relabel q) z ∈ History.plain x b)
    (pol : ∀ z ∈ leading ++ revised q ++ trailing, z.polarity = b) :
    ∀ z ∈ ((leading ++ q.pass.result.fresh.map Prod.snd ++ trailing).map (Incident.site (relabel q))).head?, z.polarity = b := by
  intro z hit
  have use : ∀ z ∈ leading ++ revised q ++ trailing, (Incident.site (relabel q) z).polarity = b :=
    fun y m => pol y m
  obtain ⟨low,none_|⟨e,eq,run⟩⟩ := al.west.2 onL
  · obtain ⟨fresh,ed⟩ := joined_empty q d_ edit search old none_
    rw [fresh,List.map_nil,List.append_nil] at hit
    unfold revised at use
    rw [ed,List.append_nil] at use
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp (List.mem_of_mem_head? hit)
    exact use p mp
  have placed := replacement_placed run (reflects_prior now
    (fun _ mz => hi _ (List.mem_append_left _ (List.mem_append_left _ mz))))
  have non : leading ≠ [] := by
    intro empty
    rw [empty,List.map_nil] at placed
    have le := (center_left (first:=first_) (v:=e.point) (by rw [eq];rfl)).1.1
    have lt := (left_below plan low).trans_le le
    have endpoints {a b : ℝ} (i : SpineCore.Interval v a b []) : a = b := by
      cases i
      rfl
    exact lt.ne (endpoints placed)
  obtain ⟨p,tail,view⟩ := List.exists_cons_of_ne_nil non
  rw [view] at hit
  cases Option.some.inj hit
  exact use p (by simp [view])

end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
