module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenDivider
import Mathlib.Tactic

/-! A single scan of the emitted queue keeps its first and last divider inside the edited window. -/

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

open CrossingWire (QueueRows)

def strip (lo hi : Loc) (τ : Params) (is : List ℕ) (ps : List Point) :=
  (is.zip ps).filterMap (fun x => if Zone.Outside lo hi τ x.2 then none else some x.1)

def drive : Machine := repeatWhileNeq (port 0) (high 15) (port 27) round

def carry (lo hi : Loc) (τ : Params) (p : Point) (i : ℕ) (past : List ℕ) :=
  if Zone.Outside lo hi τ p then past else past ++ [i]

theorem carry_links (lo hi : Loc) (τ : Params) (p : Point) (i : ℕ) (past : List ℕ) :
    next lo hi τ p i (front past) (optPtr past.getLast?) =
      (front (carry lo hi τ p i past),optPtr (carry lo hi τ p i past).getLast?) := by
  by_cases h : Zone.Outside lo hi τ p
  · simp [h,next,carry]
  simp only [next,carry,h,ite_false,List.getLast?_concat]
  cases past <;> simp [front,optPtr]

theorem carry_strip (lo hi : Loc) (τ : Params) (p : Point) (i : ℕ) (past is : List ℕ)
    (ps : List Point) :
    carry lo hi τ p i past ++ strip lo hi τ is ps =
      past ++ strip lo hi τ (i::is) (p::ps) := by
  by_cases h : Zone.Outside lo hi τ p <;> simp [carry,strip,h]

theorem drive_runs {es : List Event} {ps : List Point} {past : List ℕ}
    (c : Cursor st lo hi (headE es) (front past) (optPtr past.getLast?))
    (queue : QueueRows st.heap es)
    (valid : List.Forall₂ (Reading st.heap lo hi τ) (dividers es) ps)
    (left : TaggedPointRow st.heap lo.cache lo.point)
    (right : TaggedPointRow st.heap hi.cache hi.point) :
    ∃ t, drive.Runs st t ((fee+2)*es.length+1) st.size ∧ t.heap = st.heap ∧
      let ids := past ++ strip lo hi τ (dividers es) ps
      Cursor t lo hi .nil (front ids) (optPtr ids.getLast?) := by
  induction es generalizing st past ps with
  | nil =>
    cases valid
    have step := whileNeq_done (body:=round) (g:=port 27) (c.current.trans c.nil.symm)
    exact ⟨_,by simpa [drive] using step,rfl,by simpa [strip,dividers]⟩
  | cons e es ih =>
    cases valid with
    | @cons _ p _ ps rd rs =>
      obtain ⟨lk,sep,n,tail⟩ := queue
      obtain ⟨u,run,hp,after⟩ := round_runs (ev:=e) c lk sep rd left right
      rw [n,carry_links] at after
      have ne : st.reg (port 0) ≠ st.reg (high 15) := by
        rw [c.current,c.nil];simp [headE,Arena.front]
      obtain ⟨t,go,hp',out⟩ := ih after (hp.symm ▸ tail) (hp.symm ▸ rs)
        (hp.symm ▸ left) (hp.symm ▸ right)
      have sz : u.size = st.size := congrArg (fun g : Heap => g.keys.card) hp
      refine ⟨_,(whileNeq_step ne run go).mono (by rw [List.length_cons,Nat.mul_add];omega)
        (by omega),hp'.trans hp,?_⟩
      dsimp only at out ⊢
      rw [carry_strip] at out
      exact out

end SweepEdges
end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
