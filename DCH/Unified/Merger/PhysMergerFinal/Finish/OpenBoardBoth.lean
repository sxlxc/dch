module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBoardRun
import Mathlib.Tactic

/-! Solve disjoint and joined openings on both sides of the slab. -/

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

variable (pre : Preconditions job τ) (sg : Anchor.Signs job τ)
  (check : Bridge.Searches job events div) (signs : Signs job τ)
  (triples : NoThreeCollinear (oldOuter job τ ∪ edited job τ : Finset Point))
  (step : PaintedStep first) (search : Bool → Update.Query)
include model fixed pre sg check signs triples step search

theorem opening_both
    (low : lowCell) (west_ : Boundary.west first.pass.ctx.w = true)
    (high : highCell) (east_ : Boundary.east first.pass.ctx.w = true)
    (e f : EdgeEquality (edited job τ) (oldInner job τ) (job.x.family τ (!b)))
    (tip : endpoint false = some e.point)
    (tip' : endpoint true = some f.point)
    (wide : Span job τ low.data.start (.equality e) slabLeft.1 e.point.1)
    (wide' : Span job τ (.equality f) high.data.stop f.point.1 slabRight.1) (buff : Extra) :
    Receipt q first buff true true low.data.first low.data.second high.data.first high.data.second
      (fun ys zs => Fuse.Replacement τ low.data.start (.equality e) newTable ys ∧
        Fuse.Replacement τ (.equality f) high.data.stop newTable zs) := by
  obtain ⟨ln,hd,side,live⟩ := left_ready plan model fixed q pre low
  obtain ⟨rn,hd',side',live'⟩ := right_ready plan model fixed q pre high
  obtain ⟨metal,last⟩ := last_row q
  have supply := full_supply plan model fixed low high
  have stock := supply.perm (List.Perm.swap _ _ _)
  refine arc_runs q d pre check triples signs (left:=true) (right:=true)
    (ln:=ln) (rn:=rn) (a₀:=slabLeft.1) (b₀:=slabRight.1)
    (fun _ => ⟨hd,side⟩) (fun _ => ⟨hd',side'⟩)
    (fun _ => live) (fun _ => live') stock buff ?_
  intro regs ids loaded
  obtain ⟨query,rim⟩ := west_rim (e:=e) plan low triples west_ tip loaded.order
  obtain ⟨test,rim'⟩ := east_rim (e:=f) plan high triples east_ tip' loaded.order
  obtain ⟨v,ys,zs,n,done,marks_,new⟩ := both plan model fixed q pre sg step low west_ high east_
    side side' rim rim' wide wide' last loaded.low loaded.high (loaded.west rfl)
    (loaded.east rfl) search buff.A buff.B
  have nonempty : ids ≠ [] := by
    obtain ⟨i,eq,_⟩ := rim.read
    intro h
    rw [h] at eq
    contradiction
  refine ⟨[low.data.second,low.data.first],[high.data.first,high.data.second],ys,zs,v,n,
    ?_,List.Perm.swap _ _ _,marks_,new⟩
  rw [show choice b true true ids = separate lowMap highMap b true true
    by simp [choice,nonempty]]
  exact done

theorem opening_joined
    (low : lowCell) (west_ : Boundary.west first.pass.ctx.w = true)
    (high : highCell) (east_ : Boundary.east first.pass.ctx.w = true)
    (tip : endpoint false = none)
    (wide : Span job τ low.data.start high.data.stop slabLeft.1 slabRight.1) (buff : Extra) :
    Receipt q first buff true true low.data.first low.data.second high.data.first high.data.second
      (fun ys zs => Fuse.Replacement τ low.data.start high.data.stop newTable (ys ++ zs)) := by
  obtain ⟨ln,hd,side,live⟩ := left_ready plan model fixed q pre low
  obtain ⟨rn,hd',side',live'⟩ := right_ready plan model fixed q pre high
  obtain ⟨metal,last⟩ := last_row q
  have supply := full_supply plan model fixed low high
  have stock := supply.perm (List.Perm.swap _ _ _)
  refine arc_runs q d pre check triples signs (left:=true) (right:=true)
    (ln:=ln) (rn:=rn) (a₀:=slabLeft.1) (b₀:=slabRight.1)
    (fun _ => ⟨hd,side⟩) (fun _ => ⟨hd',side'⟩)
    (fun _ => live) (fun _ => live') stock buff ?_
  intro regs ids loaded
  have nil_ := loaded.order.length_eq
  rw [joined_no_marks tip] at nil_
  have zero : ids = [] := List.eq_nil_of_length_eq_zero (by simpa using nil_)
  have perm := List.Perm.cons low.data.second (List.Perm.swap high.data.first low.data.first [high.data.second])
  obtain ⟨v,ys,zs,n,done,marks_,new⟩ := both_joined plan model fixed q pre sg step low west_ high east_
    side side' wide last (supply.perm perm) loaded.low (loaded.west rfl)
    (loaded.combo rfl) search buff.A buff.B
  refine ⟨[low.data.second,high.data.first,low.data.first],[high.data.second],ys,zs,v,n,
    ?_,perm.symm.trans (List.Perm.swap _ _ _),marks_,new⟩
  rw [zero]
  exact done
end Board

end SideRun
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
