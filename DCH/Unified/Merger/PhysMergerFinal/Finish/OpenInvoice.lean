module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPartition
import Mathlib.Tactic

/-! Physical addresses of each wing descriptor remain isolated when its opposite endpoint moves. -/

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


namespace SweepEdges
open ColumnRay Fusion SymbolicApply
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false repeatWhileNeq whileNeq_done whileNeq_step)
variable {st : Tape} {g : Heap} {lo hi : Loc} {slotId : ℕ} {ev : Event}
  {pt : Point} {l₀ r₀ : Word} {query : Exact.Query}

open Block
variable {r₀ : Block.Frame (3+N)}
  (q : Routed r₀ y events div initial final s a elapsed work)
  {es : List Event} {ms : List (Ticket.Mark job τ)} {is : List ℕ}
local notation "emarks" => Ticket.Mark job τ


open ArchivePath (laneIds)
open Retiring (surviving)
open CrossingWire (restrictRows restrictRows_lookup)
open Indexing (retainedIds retained_simple ext_members)

variable {g' base : Heap} {x w : SiteData} {is₀ : List ℕ}
open Arc (dummy)


variable {z : SiteData} {fresh : Exact.Query} {east : Bool} {ln : Line} {bound : BoundRec}

def pairIds (z : SiteData) := Border.heads z.lo z.hi ++ z.storage.keys.toList

def desc (d : BoundRec) := d.addr :: (d.line.map Line.addr).toList

theorem heads_perm (l r : BoundRec) : (Border.heads l r).Perm (desc l ++ desc r) := by
  simp only [Border.heads,desc,List.cons_append,List.nil_append]
  exact .cons _ (List.perm_middle.symm)

theorem ids_perm (z : SiteData) :
    (pairIds z).Perm (desc z.lo ++ desc z.hi ++ z.storage.keys.toList) :=
  (heads_perm ..).append_right _

theorem ids_sub (z : SiteData) : (pairIds z).Sublist z.ids := by
  simp only [pairIds,Border.heads,SiteData.ids,List.cons_append,List.nil_append]
  exact .cons _ (.cons_cons _ (.cons_cons _ ((List.sublist_append_left _ _).append (List.Sublist.refl _))))

theorem kept_mem {i : ℕ} (mi : i ∈ floorKeys job) : i ∈ retainedIds job :=
  .tail _ (List.mem_append_left _ mi)

theorem simple_ids (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mem : z ∈ job.data.both) : (floorKeys job ++ pairIds z).Nodup := by
  have sub : z.ids.Sublist (job.data.both.flatMap SiteData.ids) :=
    by
      obtain ⟨a,b,e⟩ := List.append_of_mem mem
      rw [e,List.flatMap_append,List.flatMap_cons]
      exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  exact (retained_keys actual edit).sublist ((List.Sublist.refl _).append ((ids_sub z).trans sub))

theorem ids_live (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mem : z ∈ job.data.both) (i) (mi : i ∈ pairIds z) : i ∈ q.output.heap := by
  have m : i ∈ retainedIds job :=
    .tail _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨z,mem,(ids_sub z).subset mi⟩))
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (ext_members actual edit m)
  exact Finmap.mem_of_lookup_eq_some (output_ext q _ _ lk)

theorem desc_mem {i : ℕ} {z : SiteData} (d : Bool) (m : i ∈ desc (boundary z d)) :
    i ∈ pairIds z := by
  apply (ids_perm z).mem_iff.mpr
  apply List.mem_append_left
  cases d
  · exact List.mem_append_left _ m
  exact List.mem_append_right _ m

theorem desc_lookup {i : ℕ} (read : Refresh.Rows g z (!east) ln) (m : i ∉ desc (boundary z (!east))) :
    (revise g east z ln fresh).lookup i = g.lookup i := by
  apply frame
  · intro e;exact m (e ▸ List.mem_cons_self)
  intro e;apply m
  simp [desc,e,read.link]

theorem desc_off (nd : (pairIds z).Nodup) (e : Bool) :
    ∀ i ∈ desc (boundary z e), ∀ j ∈ desc (boundary z (!e)), i ≠ j := by
  have dis := (List.nodup_append.mp (List.nodup_append.mp ((ids_perm z).nodup_iff.mp nd)).1).2.2
  cases e
  · exact dis
  exact fun i mi j mj eq => dis j mj i mi eq.symm

theorem desc_stored (read : Refresh.Rows g z (!east) ln) (nd : (pairIds z).Nodup)
    (stored : (boundary z east).stored job.x g) :
    (boundary z east).stored job.x (revise g east z ln fresh) := by
  have eq {i} (m : i ∈ desc (boundary z east)) :
      (revise g east z ln fresh).lookup i = g.lookup i :=
    desc_lookup read (fun n => desc_off nd east _ m _ n rfl)
  refine ⟨stored.1,(eq List.mem_cons_self).trans stored.2.1,?_⟩
  intro l ml
  obtain ⟨a,b,lk,rest⟩ := stored.2.2 l ml
  have e : l.addr ∈ desc (boundary z east) := by
    simp [desc,show (boundary z east).line = some l from ml]
  exact ⟨a,b,(eq e).trans lk,rest⟩

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
