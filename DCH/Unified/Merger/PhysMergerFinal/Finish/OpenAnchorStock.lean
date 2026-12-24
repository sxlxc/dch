module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAnchorAim
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenMove
import Mathlib.Tactic

/-! After processing the adjacent arc the outer cell and its splitter are still available. -/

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

open ArchiveWindow Second CutList
open DisjointCoreBack DCH.Merger.Physical BridgeCode
open Start.Decode Refine
variable {u₁ u₂ : Loc} {v₀ : DisjointCoreTwoPhase.State}
  {k limit : ℕ}
local notation "newJob" => Refine.Job (edited job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newData" => ScanData job.data b τ (floorHeap job) (edited job τ)
   (oldInner job τ) (job.x.family τ (!b))
local notation "static" => job.data.lane (!b)

open OracleArray
open SplitterFast (fastSplitter)

open CertRefine
variable {u₃ u₄ : Loc} {p₁ p₂ : SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b))} {vs₀ : List Loc} {handle : Word} {phi : ℕ}

variable {ln rn : Line} {test : Exact.Query} {addr : Word}
  {e : EdgeEquality (edited job τ) (oldInner job τ) (job.x.family τ (!b))}
  {c d' : PointCertificate (edited job τ) (oldInner job τ) (job.x.family τ (!b))}

open TieBookWrapper (Row)
variable {metal : TieBookWrapper.Row} {start finish : Word}
  {legalLeft legalRight : Bool}

namespace Anchor

variable {anchor : SiteData} {v next : Loc} {line : Line}
open DisjointCoreTwoPhase (saved)
local notation "faceD" => DisjointCoreFront.boundary anchor (!east)
local notation "holdD" => DisjointCoreFront.boundary anchor east

variable {s₀ s₁ : DisjointCoreTwoPhase.State}

structure Stocked (job : Work root I J K G u b flip p xs h f src out)
    (g : Heap) (z : SiteData) (east : Bool) : Prop where
  layout : ∃ base, Region g base (pairIds z) ∧ Contains (floorHeap job) base
  tree : ∃ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage
  payload : Contains z.storage g
  kept : Legible job g (DisjointCoreFront.boundary z east)
  front : (DisjointCoreFront.boundary z (!east)).stored job.x g

theorem legible {side : Bool} (pre : Preconditions job τ)
    (at_ : Refine.EndAt job.x b bound) (ok : bound.matches τ side p₁)
    (old : bound.stored job.x g) : Legible job g bound := by
  cases p₁ with
  | selected _ => exact legible_selected pre.origin at_ ok old
  | equality e =>
    obtain ⟨kind,org,_⟩ := ok
    obtain ⟨v,k,contacts⟩ := at_.resolve_right (fun hh => Kind.noConfusion (kind.symm.trans hh.1))
    have named : Refine.EndAt job.data b bound := by
      refine .inl ⟨ArchiveNames.retained_origin pre.origin v ?_,k,?_⟩
      · rw [org]
        split <;> [exact e.edge.1;exact e.edge.2.1]
      intro l ml
      rw [job.post.model.other]
      exact contacts l ml
    refine ⟨old.2.1,named,⟨fun l m => (old.2.2 l m).2.2.1,?_,?_,?_⟩⟩
    · simp [Access.Supported,kind]
    · simp [facingLine,kind]
    simp [kind]

theorem stocked {q : Routed r₀ y events div initial final s a elapsed work}
    (pre : Preconditions job τ) (mem : anchor ∈ job.data.both)
    (plain : anchor ∈ History.plain job.x b)
    (ready : MachineArc.Scope q g anchor)
    (old : ClosedSite job.x q.output.heap anchor) (ok : (holdD).matches τ east p₁) :
    Stocked job g anchor east := by
  have preserved {i} (mi : i ∈ pairIds anchor) :=
    ready.site i ((ids_sub _).subset mi)
  obtain ⟨_,nd,dis⟩ := List.nodup_append.mp (simple_ids pre.actual pre.edit mem)
  have all (i) (m : i ∈ pairIds anchor) : i ∈ g := by
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (ids_live q pre.actual pre.edit mem i m)
    exact Finmap.mem_of_lookup_eq_some (preserved m r rd)

  obtain ⟨f,region⟩ := isolate nd all
  have inside : Contains (floorHeap job) f := by
    intro i r lk
    have key : i ∈ floorKeys job := by
      rw [floorHeap,restrictRows_lookup] at lk
      split at lk
      · assumption
      contradiction
    have no : i ∉ pairIds anchor := fun m => dis _ key _ m rfl
    have live := Finmap.mem_of_lookup_eq_some (ready.access i r lk)
    obtain ⟨r',rd⟩ := Finmap.mem_iff.mp (((region.domain i).mp live).resolve_left no)
    exact rd.trans ((region.keep _ _ rd).symm.trans (ready.access _ _ lk))
  have stored (dir) : (DisjointCoreFront.boundary anchor dir).stored job.x g := by
    have old' : (DisjointCoreFront.boundary anchor dir).stored job.x q.output.heap := by
      cases dir <;> [exact old.lo;exact old.hi]
    refine ⟨old'.1,preserved (desc_mem _ List.mem_cons_self) _ old'.2.1,?_⟩
    intro line m
    obtain ⟨l,r,rd,rest⟩ := old'.2.2 line m
    exact ⟨l,r,preserved (desc_mem dir (by simp [desc,show _ = some line from m])) _ rd,rest⟩
  have orig : Refine.EndAt job.x b holdD := by
    cases east <;> [exact (origin pre.clear plain).lo;exact (origin pre.clear plain).hi]
  refine ⟨⟨_,region,inside⟩,old.tree,?_,legible pre orig ok (stored _),stored _⟩
  intro i r lk
  exact preserved (List.mem_append_right _ (Finset.mem_toList.mpr
    (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)))) _ (old.stored _ _ lk)

end Anchor
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
