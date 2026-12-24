module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSelect
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Write
import Mathlib.Tactic

/-! Use the late divider read to rewrite the former equality descriptor in place. -/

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


variable {x : Exact.Query} {arc anchor : SiteData} {east : Bool} {line : Line} {wk : Word}
open DisjointCoreFront (facingLine)

def reorient (x : Exact.Query) : Exact.Query := ⟨x.c,x.d,x.a,x.b⟩

def edge (east : Bool) (arc : SiteData) (l : Line) (x : Exact.Query) :=
  Refresh.bound (reorient x) (!east) l (boundary arc (!east))

def revise (g : Heap) (east : Bool) (arc : SiteData) (l : Line) (x : Exact.Query) :=
  Refresh.write g arc (!east) l (reorient x)

theorem edge_matches {e : newEq} (rim : Rim job τ g wk e x) (east : Bool) (arc : SiteData) (l : Line) :
    (edge east arc l x).matches τ (!east) (.equality e) :=
  ⟨rfl,by cases east;exact rim.west;exact rim.east,Refresh.line (reorient x) l,
    rfl,rim.bracket.edge,rim.along⟩

theorem frame {h : Heap} {i : ℕ} (p : i ≠ (boundary arc (!east)).addr) (l : i ≠ line.addr) :
    (revise h east arc line x).lookup i = h.lookup i := by
  rw [revise,Refresh.write,Finmap.lookup_insert_of_ne _ p,Finmap.lookup_insert_of_ne _ l]

theorem read_edge {sd : Bool} {d : Data} {base : Heap}
    (rows : Refresh.Rows g arc (!east) line) :
    Refine.ReadBound d sd base (revise g east arc line x) (edge east arc line x) ∧
    (revise g east arc line x).lookup (edge east arc line x).addr =
      some (boundRow (edge east arc line x)) := by
  refine ⟨⟨?_,by intro e;contradiction,?_,by intro e;contradiction⟩,by
    simp [revise,edge,Refresh.write,Refresh.bound]⟩
  · intro l ml
    change some (Refresh.line (reorient x) line) = some l at ml
    cases Option.some.inj ml
    exact (Finmap.lookup_insert_of_ne _ rows.distinct.symm).trans (by simp)
  simp [facingLine,edge,Refresh.bound]

theorem source_rows {u : Data}
    (stock : Stock u g east arc anchor)
    (stroke : line ∈ (Boundary.face east arc).line) :
    Refresh.Rows g arc (!east) line := by
  obtain ⟨a,b,c,d,hdr⟩ := stock.header
  have ok : (boundary arc (!east)).stored u g := by
    cases east;exact stock.edge.hi;exact stock.edge.lo
  have same : (boundary arc (!east)).line = some line := by
    cases east <;> exact stroke
  have lk := (ok.2.2 _ same).2.2.1
  refine ⟨⟨_,hdr,by cases east <;> rfl⟩,⟨_,ok.2.1⟩,same,lk,?_⟩
  intro eq
  have read := ok.2.1
  rw [eq,lk] at read
  have bad : Word.ptr line.a.cache = Word.scalar (boundary arc (!east)).kind.code :=
    congrFun (Option.some.inj read) 0
  contradiction

def panel (east : Bool) : Step R_tp 10 := .seqList [
    .read (high 1) 1 (high (if east then 8 else 9)),
    .read (high 1) 2 (high (if east then 9 else 8)),
    .read (high 1) 3 (high (if east then 6 else 7)),
    .read (high 1) 4 (high (if east then 7 else 6))]

def afterPanel (st : Tape) (east : Bool) (x : Exact.Query) :=
  (((st.put (high (if east then 8 else 9)) (.ptr x.a.cache)).put
    (high (if east then 9 else 8)) (.ptr x.b.cache)).put
    (high (if east then 6 else 7)) (.ptr x.c.cache)).put
    (high (if east then 7 else 6)) (.ptr x.d.cache)

theorem panel_ready {i : ℕ} (tag : st.reg (high 1) = .ptr i)
    (nil : st.reg (high 15) = .nil) (sep : st.heap.lookup i = some (Contact.divider x))
    (east : Bool) :
    ((panel east).toRoutine (port 27)).Runs st (afterPanel st east x) 10 st.size ∧
    Contact.At (afterPanel st east x) (Contact.directed east (reorient x)) ∧
      (afterPanel st east x).reg (high 0) = st.reg (high 0) := by
  have ev : (panel east).exec st = some (afterPanel st east x) := by
    cases east <;> simp (disch := first | apply Exact.high_ne;decide | exact apart _ _ | exact (apart _ _).symm | apply Fusion.ports;decide | decide) [panel,Step.seqList,Step.exec,Store.put,tag,sep,Contact.divider,afterPanel]
  refine ⟨(Step.sound _ _ ev).1.mono (by cases east <;> decide) le_rfl,?_,?_⟩
  · simp only [Contact.At,Exact.Query.loaded,bankRegs,Fusion.reg_saved]
    change ((afterPanel st east x).reg (high 6) = _ ∧
      (afterPanel st east x).reg (high 7) = _ ∧
      (afterPanel st east x).reg (high 8) = _ ∧
      (afterPanel st east x).reg (high 9) = _) ∧
      (afterPanel st east x).reg (high 15) = _
    cases east <;> simp (disch := first | apply Exact.high_ne;decide | exact apart _ _ | exact (apart _ _).symm | apply Fusion.ports;decide | decide) [afterPanel,Store.put,Contact.directed,reorient,nil]
  cases east <;> simp (disch := first | apply Exact.high_ne;decide | exact apart _ _ | exact (apart _ _).symm | apply Fusion.ports;decide | decide) [afterPanel,Store.put]

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
