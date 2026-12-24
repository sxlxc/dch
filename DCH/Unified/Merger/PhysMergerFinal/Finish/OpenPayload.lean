module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenReserve
import Mathlib.Tactic

/-! The live descriptors of a joined splitter survive the merge and supply the sweep's two endpoint reads. -/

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


variable {bound : BoundRec} {l₀' r₀' : BoundRec} {middle : Heap}
  {gs : Heap} {east : Bool}

structure Legible (job : Work root I J K G u b flip p xs h f src out)
    (g : Heap) (d : BoundRec) : Prop where
  link : g.lookup d.addr = some (boundRow d)
  named : Refine.EndAt job.data b d
  read : Refine.ReadBound job.data b (floorHeap job) g d

theorem Legible.move (ok : Legible job g bound)
    (same : ∀ i ∈ desc bound, ∀ r, g.lookup i = some r → g'.lookup i = some r) :
    Legible job g' bound := by
  refine ⟨same _ List.mem_cons_self _ ok.link,ok.named,?_,ok.read.visible,ok.read.ends,ok.read.orient⟩
  intro l ml
  exact same _ (by simp [desc,show bound.line = some l from ml]) _ (ok.read.lines _ ml)

theorem selected_end {c : newVertex}
    (away : job.a.pivot.eval τ ∉ edited job τ)
    (ref : Refine.EndAt job.x b bound) (appear : bound.matches τ east (.selected c)) :
    Refine.EndAt job.data b bound := by
  obtain ⟨kind,org,l,ml,adj,_⟩ := appear
  obtain ⟨k,⟨v,both⟩,exit⟩ := ref.resolve_left
    (fun bad => Kind.noConfusion (kind.symm.trans bad.2.1))
  refine .inr ⟨k,⟨ArchiveNames.retained_origin away v (by rw [org]; exact c.rays.vertex),?_⟩,?_⟩
  · intro line mem
    cases Option.some.inj (ml.symm.trans mem)
    exact ⟨ArchiveNames.retained_origin away (both _ ml).1 adj.1,
      ArchiveNames.retained_origin away (both _ ml).2 adj.2.1⟩
  intro line mem
  obtain ⟨v,mv,hit⟩ := exit line mem
  exact ⟨v,mv,ArchiveNames.other_ray hit⟩

theorem legible_selected {c : newVertex}
    (away : job.a.pivot.eval τ ∉ edited job τ)
    (ref : Refine.EndAt job.x b bound) (appear : bound.matches τ east (.selected c))
    (store : bound.stored job.x g) :
    Legible job g bound :=
  ⟨store.2.1,selected_end away ref appear,read_selected away ref appear (fun l m => (store.2.2 l m).2.2.1)⟩

theorem legible_edge {line : Line} {test : Exact.Query}
    {addr : Word} {e : newEq} (rim : Rim job τ g' addr e test)
    (row : Refresh.Rows g x (!east) line) :
    Legible job (revise g east x line test) (edge east x line test) := by
  refine ⟨(read_edge (d:=job.data) (sd:=b) (base:=floorHeap job) row).2,
    .inl ⟨?_,rfl,?_⟩,(read_edge row).1⟩
  · cases east <;> [exact rim.second.1;exact rim.second.2]
  intro l ml
  change some (Refresh.line (reorient test) line) = some l at ml
  cases Option.some.inj ml
  exact ⟨rim.first.1,rim.first.2,rfl,rfl,rfl⟩

theorem Partition.payload {v : DisjointCoreTwoPhase.State}
    (part : Partition job g x w middle base)
    (sp : Split v.heap gs middle)
    (left : Legible job g x.lo) (right : Legible job g w.hi) :
    Border.Payload v base x.lo w.hi gs ∧ Legible job v.heap x.lo ∧ Legible job v.heap w.hi := by
  have keep (i) (m : i ∈ desc x.lo ++ desc w.hi) (r) (rd : g.lookup i = some r) :
      v.heap.lookup i = some r :=
    (swapSplit sp).read ((part.saved i ((heads_perm ..).mem_iff.mpr m)).trans rd)
  have low := left.move (g':=v.heap) (fun i m => keep i (List.mem_append_left _ m))
  have high := right.move (g':=v.heap) (fun i m => keep i (List.mem_append_right _ m))
  exact ⟨⟨(part.rows.push sp).perm List.perm_append_comm,fun _ _ lk => sp.read lk,
    ⟨_,low.link⟩,⟨_,high.link⟩⟩,low,high⟩

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
