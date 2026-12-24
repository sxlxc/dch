module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenRegisters
import Mathlib.Tactic

/-! Frame a prepared arc after any disjoint sweep, retaining its locator and descriptor reads. -/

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

namespace MachineArc
variable {a₁ : Inputs124} {a₂ : InputF} {st₀ : ArchivePath.State}

variable {t : Forward.Memory} {ys : List SiteData} {time : ℕ}

open BackPrep (Source)
variable {inv : Signals} {ah : CopyRegs} {arc guard : SiteData}

variable {line : Line} {i : ℕ}

structure Scope (q : Routed r₀ y events div initial final s a elapsed work)
    (g : Heap) (arc : SiteData) : Prop where
  access : Contains (floorHeap job) g
  site : ∀ i ∈ arc.ids, ∀ r, q.output.heap.lookup i = some r → g.lookup i = some r
  divs : Contains div g

theorem scope (arc : SiteData) : Scope q q.output.heap arc :=
  ⟨fun _ _ rd => output_ext q _ _ (floor_inc _ _ _ rd),fun _ _ _ rd => rd,(ledger q).1⟩

variable {q}
theorem Scope.backlink {v : Loc} {d : Bool} (ctx : Scope q g arc) (m : v ∈ job.data.lane d) :
    Pull.backlink g v := by
  obtain ⟨_,rd,a⟩ := (floor_cache m)
  exact ⟨_,ctx.access _ _ rd,a.2.2.2⟩

theorem Scope.top (ctx : Scope q g arc) (last : q.output.heap.lookup job.hi.addr = some metal) :
    g.lookup job.hi.addr = some metal := by
  have m := (endpoints job).2
  have link := ((floor_support job).loc _ _ m).trans ((intact q _ _ m).1.symm.trans last)
  exact ctx.access _ _ link

theorem Scope.rows (ctx : Scope q g arc) (row : Refresh.Rows q.output.heap arc (!east) line) :
    Refresh.Rows g arc (!east) line := by
  obtain ⟨⟨r,rd,e⟩,⟨s,lk⟩,eq,dd,ne⟩ := row
  have keys {i} (m : i ∈ desc (boundary arc (!east))) :=
    (ids_sub arc).subset (desc_mem _ m)
  exact ⟨⟨_,ctx.site _ List.mem_cons_self _ rd,e⟩,⟨_,ctx.site _ (keys List.mem_cons_self) _ lk⟩,
    eq,ctx.site _ (keys (by simp [desc,eq])) _ dd,ne⟩

theorem revise_move {r : TieBookWrapper.Row}
    (ctx : Scope q g arc) (m : i ∈ arc.ids)
    (read : (revise q.output.heap east arc line test).lookup i = some r) :
    (revise g east arc line test).lookup i = some r := by
  by_cases p : i = (boundary arc (!east)).addr
  · subst i
    simpa [revise,Refresh.write] using read
  by_cases t : i = line.addr
  · rw [revise,Refresh.write,Finmap.lookup_insert_of_ne _ p] at read ⊢
    subst i
    simpa using read
  rw [frame p t] at read ⊢
  exact ctx.site i m _ read

theorem Scope.floor (ctx : Scope q g arc) (pre : Preconditions job τ)
    (mem : arc ∈ job.data.both) (row : Refresh.Rows q.output.heap arc (!east) line) :
    Contains (floorHeap job) (revise g east arc line test) := by
  intro i r lk
  have key : i ∈ floorKeys job := by
    rw [floorHeap,restrictRows_lookup] at lk
    split at lk
    · assumption
    contradiction
  have off := (List.nodup_append.mp (simple_ids pre.actual pre.edit mem)).2.2
  have no : i ∉ desc (boundary arc (!east)) :=
    fun m => off _ key _ (desc_mem _ m) rfl
  exact (desc_lookup (ctx.rows row) no).trans (ctx.access _ _ lk)

theorem allocation_mem {i : ℕ} (m : i ∈ desc x.lo ++ desc w.hi) : i ∈ allocation x w :=
  List.mem_append_right _ (List.mem_append_right _ ((heads_perm ..).mem_iff.mpr m))

theorem move
    (input : PreparedArc job τ legalLeft legalRight g x w vs₀ p₁ p₂ u₁ u₂ start finish)
    (floor : Contains (floorHeap job) g')
    (read : ∀ i ∈ allocation x w, ∀ r, g.lookup i = some r → g'.lookup i = some r) :
    PreparedArc job τ legalLeft legalRight g' x w vs₀ p₁ p₂ u₁ u₂ start finish := by
  refine ⟨input.recipe,⟨input.cells.free,?_,floor,?_,?_⟩,
    input.west.move (fun i m => read i (allocation_mem (List.mem_append_left _ m))),
    input.east.move (fun i m => read i (allocation_mem (List.mem_append_right _ m))),
    input.guards,input.segment⟩
  · intro i mi
    obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (input.cells.allocated _ mi)
    exact Finmap.mem_of_lookup_eq_some (read _ mi _ lk)
  · intro i r lk
    have key := Finset.mem_toList.mpr (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk))
    exact read _ (List.mem_append_left _ key) _ (input.cells.left _ _ lk)
  intro i r lk
  have key := Finset.mem_toList.mpr (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk))
  exact read _ (List.mem_append_right _ (List.mem_append_left _ key)) _ (input.cells.right _ _ lk)

end MachineArc
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
