module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenStitch
public import DCH.Unified.Merger.PhysMergerFinal.Border.Side
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSelect
import Mathlib.Tactic

/-! A uniform stitching specification for one open side or both sides together. -/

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
  (plan : Plan d us vs m)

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

open MergerCharges Set
variable {l' r' c' e' : ℝ} {v : Point}

local notation "oldTip" => SiteEnd (oldOuter job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newTip" => SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newEq" => EdgeEquality (edited job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newTable" => Reverse.table job τ

local notation "loX" => Prod.fst (job.lo.eval τ)
local notation "hiX" => Prod.fst (job.hi.eval τ)
local notation "newVertex" => PointCertificate (edited job τ) (oldInner job τ) (job.x.family τ (!b))


namespace Arc
open Border PacketSite SplitterFast Splitter
variable {x w z : SiteData} {rows : List Loc} {l₁ l₂ : SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b))}
  {base g : Heap} {left right : Bool} {e : EdgeEquality (edited job τ) (oldInner job τ) (job.x.family τ (!b))}

def dummy (d : BoundRec) := Candidate.header false 0 d d [] .nil 0 ∅

theorem cost_dummy (d : BoundRec) : siteReserve (dummy d) = 0 := by
  simp [siteReserve,dummy,Candidate.header]

theorem no_edge (d : BoundRec) : HasEdge false (dummy d) := ⟨rfl,rfl⟩
theorem remains (job : Start.Work root I J K G u b flip p xs h f src out) (d : BoundRec) :
    Preserved job (dummy d) := ⟨List.nil_subset _,.nil⟩

theorem keys {items : List Loc} {ks : List ℝ}
    (rel : ks.Forall₂ (fun k v => v.virtual = false → k = v.point.pt.1) items)
    (all : ∀ v ∈ items, v.virtual = false) : ks = Candidate.keys items := by
  induction rel with
  | nil => rfl
  | cons key _ ih =>
    exact congrArg₂ List.cons (key (all _ List.mem_cons_self)) (ih (fun _ m => all _ (.tail _ m)))

structure Recipe (job : Start.Work root I J K G u b flip p xs h f src out)
    (τ : Params) (left right : Bool) (x w : SiteData) (rows : List Loc)
    (a d : SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b))) : Prop where
  west : HasEdge left x
  east : HasEdge right w
  first : Preserved job x
  second : Preserved job w
  interval : Border.Interval job.data b τ (x.inner ++ rows ++ w.inner) a d
  lo : x.lo.matches τ false a
  hi : w.hi.matches τ true d
  tests : ∀ z, Border.Joined x w rows z → z.inner = x.inner ++ rows ++ w.inner →
    z.lo = x.lo → z.hi = w.hi → Stamp.Guards τ (edited job τ) (oldInner job τ) (job.x.family τ (!b)) z
  bound : rows.length ≤ xs.length

theorem Recipe.stitch (ok : Recipe job τ left right x w rows l₁ l₂)
    (real : Real job τ) {st : ArchivePath.State}
    (sp : Split st.heap x.storage (w.storage ∪ base)) (apart : w.storage.Disjoint base)
    (lo : st.reg 0 = x.handle) (hi : st.reg 32 = w.handle)
    (path : Candidate.Segment base (st.reg 34) (st.reg 33) rows.reverse) :
    ∃ t phi g cost, (Arc.stitch left right).Runs st t cost (mergePeak st x w rows base) ∧
      let z := site b x w rows (t.reg 0) phi g
      Split t.heap g base ∧ (∃ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage) ∧
      Stamp.Guards τ (edited job τ) (oldInner job τ) (job.x.family τ (!b)) z ∧
      cost + siteReserve z ≤ siteReserve x + siteReserve w + allowanceRate*(1+xs.length) := by
  obtain ⟨marks,ord⟩ := real ok.interval
  have L := keys ok.first.2 (fun v m => marks v (by simp [m]))
  have R := keys ok.second.2 (fun v m => marks v (by simp [m]))
  obtain ⟨t,phi,g,cost,run,cut,joined,bill⟩ :=
    stitch_runs b ok.west ok.east sp apart lo hi path L R ord
  have tests := ok.tests _ joined rfl rfl rfl
  obtain ⟨c,tree,_⟩ := joined
  exact ⟨t,phi,g,cost,run,cut,⟨_,tree⟩,tests,bill.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left ok.bound _)) _)⟩

end Arc
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
