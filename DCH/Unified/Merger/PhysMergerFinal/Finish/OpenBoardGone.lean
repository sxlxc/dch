module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBoardServed
import Mathlib.Tactic

/-! The two boundary flags determine which old sites were removed. -/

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
  {q : Routed r₀ y events div initial final s a elapsed work}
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
variable {metal : TieBookWrapper.Row} {start : Word}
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

open Indexing.Old
variable {left right : Bool} {other : SiteData} {ids : List ℕ}
  {v₁ : Board.Memory} {a₀ b₀ : ℝ}

variable {z : SiteData} {otherReg : Pad 124} {v : Board.Memory}
  {lead tail_ : List SiteData} {spare : Pad DeviceWidth} {charge : ℕ}


variable {scope : Margin.Scope job} {bank : Pad DeviceWidth}
variable {L R' : List SiteData} {n : ℕ}
open ArchivePath (Walk)

variable {t₀ : Params} {next : First a target elapsed t₀}
  {scope' : Margin.Scope job} {L' R₀ : List SiteData} {n' : ℕ}

theorem Served.removed (one : Served q first left right scope bank L R' n) :
    scope.gone ⊆ spine job.x := by
  obtain ⟨z,x,w,y,us_,vs_,win,_⟩ := one.exposed
  rw [Margin.Scope.gone,us_,vs_]
  intro i m
  rcases List.mem_append.mp m with m|m
  · cases left
    · contradiction
    rcases List.mem_cons.mp m with rfl|m
    · exact (win.left rfl).2.1
    obtain rfl := List.mem_singleton.mp m
    exact (win.left rfl).2.2
  cases right
  · contradiction
  rcases List.mem_cons.mp m with rfl|m
  · exact (win.right rfl).2.1
  obtain rfl := List.mem_singleton.mp m
  exact (win.right rfl).2.2

theorem Served.same_gone (one : Served q first left right scope bank L R' n)
    (two : Served q next left right scope' bank L' R₀ n') :
    scope.gone = scope'.gone := by
  have size {act : Bool} {ls : List ℕ} (w : Margin.Wing act ls) : ls.length = 2 * act.toNat := by
    cases act
    · obtain rfl : ls = [] := w
      rfl
    obtain ⟨_,_,rfl⟩ : ∃ a b, ls = [a,b] := w
    rfl

  have us_ := scope.left.symm.trans scope'.left
  have vs_ := scope.right.symm.trans scope'.right
  have len : scope.l.length = scope'.l.length := by
    have l := congrArg List.length us_
    rwa [List.length_append,List.length_append,size one.west_,size two.west_,Nat.add_right_cancel_iff] at l
  have a := List.append_inj_right us_ len
  have b := List.append_inj_left vs_ ((size one.east_).trans (size two.east_).symm)
  have same : scope.gone.map SiteData.addr = scope'.gone.map SiteData.addr := by
    rw [Margin.Scope.gone,Margin.Scope.gone,List.map_append,List.map_append,a,b]
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  have nd := SpineBack.unique live.origin.choose_spec.1
  suffices ∀ l r : List SiteData, l ⊆ spine job.x → r ⊆ spine job.x →
      l.map SiteData.addr = r.map SiteData.addr → l = r from
    this _ _ one.removed two.removed same
  intro l
  induction l with
  | nil =>
    intro r _ _ e
    simpa using e
  | cons i l ih =>
    rintro (_|⟨j,r⟩) x y e
    · contradiction
    obtain ⟨h,t⟩ := List.cons.inj e
    exact congrArg₂ List.cons
      (List.inj_on_of_nodup_map nd (x List.mem_cons_self) (y List.mem_cons_self) h)
      (ih r (fun _ m => x (.tail _ m)) (fun _ m => y (.tail _ m)) t)
end Board

end SideRun
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
