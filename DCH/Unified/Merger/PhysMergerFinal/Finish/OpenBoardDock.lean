module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBoard
import Mathlib.Tactic

/-! Place the opening routine in an extended register bank while preserving the full caller. -/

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
set_option maxHeartbeats 160000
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

open MachineArc (Signals Inputs124 InputF CopyRegs SourceMap Device Width)
open WingChain
namespace SideRun
variable {M : ℕ} {image : SourceMap M} {reg : Fin M → Word}

variable {a₁ : Inputs124} {a₂ : InputF} {st₀ : ArchivePath.State}

variable {t : Forward.Memory} {ys : List SiteData} {time : ℕ}

open BackPrep (Source)
variable {inv : Signals} {ah : CopyRegs} {arc guard : SiteData}

variable {line : Line} {i : ℕ}

variable {tag : Word} {pad : Fin R_tp → Word} {blank : Fin MachineArc.Width → Word}

variable {after : Store Device 10}

variable {anchor : SiteData} {o : Store Anchor.Device 10} {zs : List SiteData}
  {oldRows : List SiteData} {pair : Fin 2 → Word} {p₃ p₄ : SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b))}
  {inbox : Pad (Loaded M)} {sideHeap : Heap}

open MachineArc (held SourceArgs)

variable {A B : Scratch}

namespace Board
variable {regs : Pad beginWidth} {buff : Extra} {br : Branch beginWidth} {z₀ : Store (Both beginWidth) 10}
  {lo₂ hi₂ : List SiteData} {cut : List SiteData}
local notation "staRows" => q.pass.result.sta
local notation "editRows" => q.pass.result.edit
local notation "mixedRows" => (q.pass.result.fresh.map Prod.snd)
local notation "coreIds" => List.flatMap SiteData.ids (staRows ++ editRows)

open Traversal (available)

open BackPrep (Source)
theorem ins {M N} (f : Fin M → Fin N)
    (eq : ∀ i, (f i).val = i.val) : Function.Injective f :=
  fun i j h => Fin.ext ((eq i).symm.trans ((congrArg Fin.val h).trans (eq j)))
def fee := (2 * WindowSize - 1) + 1

private theorem represent (M N : ℕ) (r : Pad (M+N)) (g : Heap) :
    ∃ a : Pad M, ∃ b : Pad N, r = (Banks.store a b g).reg := by
  let z : Store (M+N) 10 := ⟨r,g⟩
  exact ⟨(z.base (R:=M) (K:=N)).reg,z.extra (R:=M) (K:=N),(congrArg Store.reg (Store.extend_base z)).symm⟩

private theorem indiv (M : ℕ) (r : Pad (WidthOut M)) (g : Heap) :
    ∃ a : Pad M, ∃ x, r = (stage a x g).reg := by
  obtain ⟨r1,free,rfl⟩ := represent (Loaded M) 16 r g
  obtain ⟨r2,guard,rfl⟩ := represent (Wait M) Anchor.Device r1 g
  obtain ⟨a,pulse,rfl⟩ := represent M Device r2 g
  exact ⟨a,⟨pulse,guard,free⟩,rfl⟩

private theorem stacked {M} (r : Pad M) (A B : Scratch) (g : Heap) (v w : Pad 16) :
    (Banks.store (Banks.store (stage (stage r A g).reg B g).reg v g).reg w g).reg =
    (((entryBoard r A B g).extend v).extend w).reg := by
  simp only [entryBoard,stage,board,Banks.store,Store.extend]

private theorem bare (r : Pad DeviceWidth) (g : Heap) :
    ∃ p : Pad WindowSize, ∃ buff, r = (prepare p buff g).reg := by
  obtain ⟨r₁,v,rfl⟩ := represent (Both beginWidth + 16) 16 r g
  obtain ⟨r₂,u,rfl⟩ := represent (Both beginWidth) 16 r₁ g
  obtain ⟨r₃,B,rfl⟩ := indiv (WidthOut beginWidth) r₂ g
  obtain ⟨r₄,A,rfl⟩ := indiv beginWidth r₃ g
  obtain ⟨r₅,log,rfl⟩ := represent (WindowSize + startupWidth) Indexing.Old.logWidth r₄ g
  obtain ⟨p,edge,rfl⟩ := represent WindowSize startupWidth r₅ g
  exact ⟨p,⟨edge,log,A,B,u,v⟩,stacked _ A B g u v⟩

private theorem baseKeep (p : Pad WindowSize) (buff : Extra) (g : Heap) :
    (prepare p buff g).reg ∘ packet = p := by
  have one : ((Banks.store p buff.edge g).extend buff.log).reg ∘ packetAt = p := by
    funext i
    exact (Banks.left_reg (Banks.store p buff.edge g).reg buff.log g _).trans (Banks.left_reg ..)
  funext i
  exact (congrFun (keep ((Banks.store p buff.edge g).extend buff.log).reg buff g)
    (packetAt i)).trans (congrFun one i)

def entry : Fin WindowSize ↪ Fin DeviceWidth :=
  ⟨packet,by
    intro i j e
    let g : Heap := ∅
    let p : Pad WindowSize := fun k => .ptr k.val
    let a : Scratch := ⟨fun _ => .nil,fun _ => .nil,fun _ => .nil⟩
    let b : Extra := ⟨fun _ => .nil,fun _ => .nil,a,a,fun _ => .nil,fun _ => .nil⟩
    have eq : p i = p j := (congrFun (baseKeep p b g) i).symm.trans
      ((congrArg (prepare p b g).reg e).trans (congrFun (baseKeep p b g) j))
    exact Fin.ext (Word.ptr.inj eq)⟩

def input (N : ℕ) (i : Fin WindowSize) : Source (Block.count (3+N)) := .copy (bundle N i)
def zero (N : ℕ) := bundle N (scanIx 0)

def installed (N : ℕ) (b left right : Bool) :=
  Mount.filled entry (zero N) (input N) (program b left right)

theorem exists_pad (blank : Pad DeviceWidth) :
    ∃ buff : Extra, (prepare q.packet buff q.output.heap).reg =
      Mount.values entry (input N) q.output.reg blank := by
  obtain ⟨p,buff,eq⟩ := bare (Mount.values entry (input N) q.output.reg blank) q.output.heap
  have eqp : p = q.packet := by
    rw [←baseKeep p buff q.output.heap,←eq]
    funext i
    exact Mount.values_get entry (input N) q.output.reg blank i
  exact ⟨buff,eqp ▸ eq.symm⟩

theorem installed_runs {blank : Pad DeviceWidth} {left right : Bool}
    {t : Board.Memory}
    (eq : (prepare q.packet buff q.output.heap).reg =
      Mount.values entry (input N) q.output.reg blank)
    (run : (program b left right).Runs (prepare q.packet buff q.output.heap) t k limit) :
    (installed N b left right).Runs (q.output.extend blank)
      (Banks.store q.output.reg t.reg t.heap) (fee+k) limit := by
  have zero_ : q.output.reg (zero N) = .nil := q.stamp 0
  have peak : q.output.heap.keys.card ≤ limit := run.input_size
  have packed : prepare q.packet buff q.output.heap =
      ⟨Mount.values entry (input N) q.output.reg blank,q.output.heap⟩ :=
    (Store.mk.injEq ..).mpr ⟨eq,rfl⟩
  rw [packed] at run
  have r := Mount.filled_runs entry (zero N) (input N) (program b left right) zero_ run
  rw [Mount.toll (zero N) (input N) (fun i => .inr ⟨bundle N i,rfl⟩),max_eq_right peak] at r
  exact r
end Board

end SideRun
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
