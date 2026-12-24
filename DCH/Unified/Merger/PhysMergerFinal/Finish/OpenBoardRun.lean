module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBoardEnd
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenReadBoth
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenRoutes
import Mathlib.Tactic

/-! Combine journal extraction, routing and the replacement machine through a common contract. -/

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
set_option maxHeartbeats 105000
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

variable {req : List SiteData → List SiteData → Prop}
  {other_ : SiteData}

structure LoadedEdges (first : First a target elapsed τ) (div : Heap)
    (left right : Bool) (x guard w other : SiteData) (ln rn : Line)
    (v : Pad beginWidth) (ids : List ℕ) : Prop where
  order : List.Forall₂ (Fits job τ div) ids ((Reverse.bands first).reverse.flatMap Ticket.ends).reverse
  low : SourceArgs job (v ∘ lowMap) (front ids)
  high : SourceArgs job (v ∘ highMap) (optPtr ids.getLast?)
  west : left = true → held (v ∘ lowMap) false x guard ln
  east : right = true → held (v ∘ highMap) true w other rn
  combo : right = true → held (v ∘ lowMap) true w other rn


def selectedLeft (left : Bool) :=
  (if left then outPorts beginWidth else empty lowMap).map (prior (WidthOut beginWidth))

def leftEnd (left : Bool) : Fin DeviceWidth :=
  Fin.castAdd 16 (Fin.castAdd 16 (selectedLeft left).eLast)

theorem left_index {jobLeft jobRight : Bool} (b : Bool)
    (ids : List ℕ) : (choice b jobLeft jobRight ids).left =
      selectedLeft jobLeft := by
  cases jobLeft <;> cases jobRight <;> cases ids <;> rfl

theorem marked_move {us vs : List SiteData} (eq : us.Perm vs) :
    Second.marked τ us ⊆ Second.marked τ vs := by
  intro p mp
  obtain ⟨z,mz,e,me,hit⟩ := Selection.marked_iff.mp mp
  exact Selection.marked_iff.mpr ⟨z,eq.subset mz,e,me,hit⟩

def Supplies (q : Routed r₀ y events div initial final s a elapsed work)
    (first : First a target elapsed τ) (buff : Extra) (v : Pad beginWidth) (ids : List ℕ)
    (l r : Bool) (cut : List SiteData) (request : List SiteData → List SiteData → Prop) :=
  ∃ lo hi ys zs state time,
    Trace first q.output.heap v lo hi ys zs (choice b l r ids) buff.A buff.B state time ∧
      (lo ++ hi).Perm cut ∧
      Second.marked τ (lo ++ hi) ⊆ Second.marked τ (ys ++ zs) ∧ request ys zs


def atSlot (east active : Bool) (i : Fin 24) : Fin DeviceWidth :=
  saved beginWidth (lowMap (if active then MachineArc.takeBank east i else 51))

def tabs (left right : Bool) : Fin 6 → Fin DeviceWidth :=
  ![atSlot false left 1, atSlot false left 0, atSlot false left 14,
    atSlot true right 0, atSlot true right 1, atSlot true right 14]

structure SavedTabs (bank : Pad DeviceWidth) (left right : Bool) (xs ys : List SiteData) : Prop where
  low : left → ∃ z x ln, xs = [z,x] ∧ ln ∈ x.hi.line ∧
    bank (tabs left right 0) = .ptr z.addr ∧ bank (tabs left right 1) = .ptr x.addr ∧
    bank (tabs left right 2) = .ptr ln.b.addr ∧
    bank (saved beginWidth (lowMap 13)) = .ptr ln.a.addr
  high : right → ∃ w y rn, ys = [w,y] ∧ rn ∈ w.lo.line ∧
    bank (tabs left right 3) = .ptr w.addr ∧ bank (tabs left right 4) = .ptr y.addr ∧
    bank (tabs left right 5) = .ptr rn.b.addr
  nil : bank (saved beginWidth (lowMap 51)) = .nil

theorem read_tabs {bank : Pad DeviceWidth} {left right : Bool} {v : Pad beginWidth}
    {z x w y : SiteData} {ln rn : Line}
    (same : bank ∘ saved beginWidth = v) (nil : v (lowMap 51) = .nil)
    (lo : left → ln ∈ x.hi.line ∧ held (v ∘ lowMap) false x z ln)
    (hi : right → rn ∈ w.lo.line ∧ held (v ∘ lowMap) true w y rn) :

    SavedTabs bank left right (if left then [z,x] else []) (if right then [w,y] else []) := by
  refine ⟨?_,?_,(congrFun same _).trans nil⟩
  · intro act
    obtain ⟨m,hold⟩ := lo act
    subst left
    have h i := (congrFun same _).trans (hold i)
    exact ⟨z,x,ln,rfl,m,h 1,h 0,h 14,h 13⟩
  · intro act
    obtain ⟨m,hold⟩ := hi act
    subst right
    have h i := (congrFun same _).trans (hold i)
    exact ⟨w,y,rn,rfl,m,h 0,h 1,h 14⟩

def Receipt (q : Routed r₀ y events div initial final s a elapsed work)
    (first : First a target elapsed τ) (buff : Extra) (l r : Bool)
    (guard x w other : SiteData) (request : List SiteData → List SiteData → Prop) :=
  ∃ t ys zs n, (program b l r).Runs (prepare q.packet buff q.output.heap) t n
      (q.output.size + 4*MachineArc.allowance I xs) ∧
    Opening q first t (dropped guard x w other l r) ys zs n ∧
    (∀ tab, Retiring.Located job tab → t.reg ∘ journal =
        Indexing.Old.log (fun v => (tab v).addr) guard x w other l r) ∧
    t.reg (leftEnd l) = endAt ys ∧
    Second.marked τ (dropped guard x w other l r) ⊆ Second.marked τ (ys ++ zs) ∧
    SavedTabs t.reg l r (if l then [guard,x] else []) (if r then [w,other] else []) ∧
    request ys zs

theorem arc_runs (d : Passage first s y events div initial final work)
    (pre : Preconditions job τ) (search : Bridge.Searches job events div)
    (triples : NoThreeCollinear (oldOuter job τ ∪ edited job τ : Finset Point))
    (signs : Signs job τ)
    (l : ReadySide q false left x guard τ a₀ ln) (r : ReadySide q true right w other τ b₀ rn)
    (left_ : left → [x,guard] ⊆ job.data.archive b)
    (right_ : right → [w,other] ⊆ job.data.archive b)
    (stock : Input job (dropped guard x w other left right))
    (buff : Extra)
    (prove : ∀ v ids, LoadedEdges first div left right x guard w other ln rn v ids →
      Supplies q first buff v ids left right (dropped guard x w other left right) req) :
    Receipt q first buff left right guard x w other req := by
  obtain ⟨regs,ids,start,packet_,log_,order,L,R,lo,hi⟩ :=
    begin_runs q d triples signs l r left_ right_ stock.plain buff.edge buff.log
  obtain ⟨low,high,ys,zs,z₀,n,trace,pr,marks_,yes⟩ :=
    prove regs ids ⟨order,L,R,fun e => (lo e).1,fun e => (hi e).2,fun e => (hi e).1⟩
  obtain ⟨t,run,done,bank⟩ := complete_runs q (buff:=buff) (lo₂:=low) (hi₂:=high)
    (key:=lowMap 51) pre search (stock.perm pr.symm) packet_ L.nil pr trace
  obtain ⟨endRun,out⟩ := finished q (buff:=buff) (left:=left) (right:=right)
    (ids:=ids) (regs:=regs) L packet_ (startFrom_runs q (buff:=buff) start) run done
  refine ⟨t,ys,zs,_,endRun,out,?_,?_,Finset.Subset.trans (marked_move pr.symm) marks_,?_,yes⟩
  rotate_left
  · have read := trace.left
    rw [left_index] at read
    exact (congrFun bank (selectedLeft left).eLast).trans read.last
  · exact read_tabs done.same L.nil (ln:=ln) (rn:=rn)
      (fun act => ⟨(l act).2.stroke,(lo act).1⟩)
      (fun act => ⟨(r act).2.stroke,(hi act).1⟩)
  intro tab loc
  funext i
  exact (congrFun done.same (logAt i)).trans (congrFun (log_ tab loc) i)

end Board

end SideRun
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
