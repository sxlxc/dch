module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBoardWindow
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBoardBind
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBoardCompact
import Mathlib.Tactic

/-! Transfer both archive lists and the refreshed spine to the detached heap. -/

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


structure Served (q : Routed r₀ y events div initial final s a elapsed work)
    (first : First a target elapsed τ) (left right : Bool)
    (scope : Margin.Scope job) (reg : Pad DeviceWidth)
    (L R : List SiteData) (time : ℕ) : Prop where
  west_ : Margin.Wing left (scope.us.map SiteData.addr)
  east_ : Margin.Wing right (scope.vs.map SiteData.addr)
  exposed : ∃ z x w other,
    scope.us = Trimmed.west z x left ∧ scope.vs = Trimmed.eastWing w other right ∧
    Window job left right z x w other ∧
    ∀ tab, Retiring.Located job tab → reg ∘ journal =
      Indexing.Old.log (fun v => (tab v).addr) z x w other left right
  recorded : ∃ next, Split scope.recorded.heap scope.ext (next ∪ Margin.rest events div f) ∧
    next.Disjoint (Margin.rest events div f) ∧
    next.keys = ((q.pass.result.sta ++ (L ++ q.pass.result.edit ++ R)).flatMap SiteData.ids).toFinset
  unique : ((q.pass.result.sta ++ (L ++ q.pass.result.edit ++ R)).flatMap SiteData.ids).Nodup
  pins : SavedTabs reg left right scope.us scope.vs
  packet_ : reg ∘ packet = q.packet
  end_ : reg (leftEnd left) = endAt L
  book : Book scope.recorded.heap q.pass.result.sta (L ++ q.pass.result.edit ++ R)
    (L ++ q.pass.result.fresh.map Prod.snd ++ R)
  edges : ports.Reads reg (L ++ q.pass.result.edit ++ R) (L ++ q.pass.result.fresh.map Prod.snd ++ R)
  origin : Sources job τ (L ++ R)
  carried : Second.marked τ scope.gone ⊆ Second.marked τ (L ++ R)
  budget : ∀ x, OpenBudget first x (archiveReserve scope.gone) (L ++ R) time
    (rate + padFee) 228

variable {req : List SiteData → List SiteData → Prop}

theorem bind_effect
    (pre : Preconditions job τ) (search : Bridge.Searches job events div)
    (on_ : left || right)
    (active : Window job left right z x w other)
    (eq : (prepare q.packet buff q.output.heap).reg = spare)
    (otherReg : Pad 124)
    (ok : Receipt q first buff left right z x w other req) :
    ∃ scope : Margin.Scope job, ∃ regs l r n,
      (mounted b left right).Runs (Banks.store spare otherReg q.output.heap)
        (Banks.store regs scope.recorded.reg scope.recorded.heap) n (q.output.size + 4*MachineArc.allowance I xs) ∧
      Served q first left right scope regs l r n ∧ req l r := by
  obtain ⟨v,l,r,k,run,ready,log,end_,marks_,bracket,yes⟩ := ok
  obtain ⟨⟨l₀,eqL⟩,⟨r₀',eqR⟩,ll,rr,ms⟩ := active.sides
  obtain ⟨top,before,post⟩ := oldRegs q v otherReg
  obtain ⟨base,old,new⟩ := ready.swap
  obtain ⟨scope,next,fire,us_,vs_,_,_,split,prior,dis,keys⟩ :=
    Margin.update_frame q (st:=loadOld q v otherReg) (newRows:=l ++ q.pass.result.edit ++ r)
      pre.edit search eqL eqR ms old new ll rr on_ top before post
  have done := mounted_runs q eq ready.same run fire
  have same : scope.gone = dropped z x w other left right := by
    rw [Margin.Scope.gone,us_,vs_,Trimmed.parts]
  refine ⟨scope,v.reg,l,r,_,done,⟨us_.symm ▸ ll,vs_.symm ▸ rr,⟨_,_,_,_,us_,vs_,active,log⟩,
    ⟨_,split,dis,keys⟩,new.unique,?_,ready.same,end_,?_,ready.edges,ready.sources,?_,?_⟩,yes⟩
  · rw [us_,vs_]
    exact bracket
  · apply ready.book.move
    intro i mi
    have mem : i ∈ next := by
      rw [←Finmap.mem_keys,keys]
      exact List.mem_toFinset.mpr mi
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp mem
    exact ((split.swap dis).1.read rd).trans ((prior.swap dis).1.read rd).symm
  · rwa [same]
  intro x
  rw [same]
  exact (ready.budget x).overhead padFee

variable {scope : Margin.Scope job} {reg₀ : Pad DeviceWidth} {L R' : List SiteData} {n : ℕ}
variable {q}

theorem Served.savedLeft (done : Served q first left right scope reg₀ L R' n) (act : left) :
    ∃ z x ln, scope.us = [z,x] ∧ ln ∈ x.hi.line ∧
    reg₀ (tabs left right 0) = .ptr z.addr ∧ reg₀ (tabs left right 1) = .ptr x.addr ∧
    reg₀ (tabs left right 2) = .ptr ln.b.addr ∧
    reg₀ (saved beginWidth (lowMap 13)) = .ptr ln.a.addr := done.pins.low act

theorem Served.savedRight (done : Served q first left right scope reg₀ L R' n) (act : right) :
    ∃ w y rn, scope.vs = [w,y] ∧ rn ∈ w.lo.line ∧
    reg₀ (tabs left right 3) = .ptr w.addr ∧ reg₀ (tabs left right 4) = .ptr y.addr ∧
    reg₀ (tabs left right 5) = .ptr rn.b.addr := done.pins.high act

theorem Served.nils (done : Served q first left right scope reg₀ L R' n) :
    (left = false → reg₀ (tabs left right 0) = .nil ∧
      reg₀ (tabs left right 1) = .nil ∧ reg₀ (tabs left right 2) = .nil) ∧
    (right = false → reg₀ (tabs left right 3) = .nil ∧
      reg₀ (tabs left right 4) = .nil ∧ reg₀ (tabs left right 5) = .nil) := by
  constructor <;> rintro rfl <;> exact ⟨done.pins.nil,done.pins.nil,done.pins.nil⟩

theorem Served.bracket (done : Served q first left right scope reg₀ L R' n) :
    ∀ a b, scope.us = [a,b] → ∀ line ∈ b.hi.line, reg₀ (saved beginWidth (lowMap 13)) = .ptr line.a.addr := by
  intro a b eq line mem
  cases left with
  | false =>
    obtain ⟨_,_,_,_,us_,_⟩ := done.exposed
    rw [us_] at eq
    contradiction
  | true =>
    obtain ⟨_,x,ln,listEq,m,_,_,_,ptr⟩ := done.savedLeft rfl
    rw [listEq] at eq
    have eq' : x = b := (List.cons.inj (List.cons.inj eq).2).1
    subst b
    have ee : line = ln := Option.some.inj (mem.symm.trans m)
    rwa [ee]

end Board

end SideRun
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
