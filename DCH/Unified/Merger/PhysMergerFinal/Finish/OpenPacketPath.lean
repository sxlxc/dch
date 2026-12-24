module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenDivided
import Mathlib.Tactic

/-! The fresh packet is still a backwards-readable segment after the post-sweep scrub. -/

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


open Direct (last)

variable {us₀ bs cs : List Loc} {e : newEq} {x : Exact.Query} {w₀ : Word}

def Intact (job : Start.Work root I J K G u b flip p xs h f src out) (g : Heap) :=
  ∀ d, ∀ v ∈ job.data.lane d, g.lookup v.addr = job.ext.lookup v.addr ∧
    g.lookup v.cache = job.ext.lookup v.cache

theorem intact : Intact job q.output.heap := by
  intro d v mv
  obtain ⟨pre,post,eq⟩ := List.append_of_mem mv
  have live := front_pinned job.post (base:=job.ext) (fun _ _ h => h) d
  obtain ⟨_,row,_⟩ := live.links _ _ _ eq
  obtain ⟨_,cache,_⟩ := live.caches _ mv
  obtain ⟨keep,keep'⟩ := q.selected.batch.scrub.batch.lane _ _ mv
  exact ⟨(q.included _ _ (keep.trans row)).trans row.symm,
    (q.included _ _ (keep'.trans cache)).trans cache.symm⟩

theorem endof (us₀ : List Loc) (v : Loc) : last (us₀ ++ [v]) = .ptr v.addr := by
  simp [last,List.getLast?_append,optPtr]

theorem ne_stop {stop : Word} {v : Loc} {i : ℕ}
    (ok : Candidate.Segment g stop (.ptr i) (v::bs)) : Word.ptr i ≠ stop := by
  cases ok with
  | step ne _ _ _ _ _ => exact ne

theorem segment_old (ok : Intact job g)
    (seq : job.data.lane b = us₀ ++ bs ++ cs) :
    Candidate.Segment g (last us₀) (last (us₀ ++ bs)) bs.reverse := by
  have live := front_pinned job.post (base:=job.ext) (fun _ _ h => h) b
  induction bs using List.reverseRecOn generalizing cs with
  | nil => rw [List.append_nil];exact .done
  | append_singleton bs v ih =>
    have e : job.data.lane b = (us₀ ++ bs) ++ v :: cs := by simpa using seq
    obtain ⟨r,lk,_,p,a,_⟩ := live.links _ _ _ e
    have mem : v ∈ job.data.lane b := by simp [e]
    obtain ⟨keep,keep'⟩ := ok _ _ mem
    have old := (live.backward seq).2
    rw [←List.append_assoc,endof,List.reverse_append,List.reverse_singleton,List.singleton_append] at old ⊢
    obtain ⟨_,rd,px,_⟩ := live.caches v mem
    exact .step (ne_stop old) (keep.trans lk) a p ⟨_,keep'.trans rd,px⟩ (ih e)

theorem source (job : Start.Work root I J K G u b flip p xs h f src out)
    (legal : J.Legal) : ∃ pre post,
    job.data.lane b = (pre ++ [job.lo]) ++ (frontSource job.post).patch.fresh ++ job.hi::post := by
  let patch := (frontSource job.post).patch
  refine ⟨patch.pre,patch.post,?_⟩
  obtain ⟨left,right⟩ := frontPatch_ends job.post legal
  have t : job.data.lane b = patch.pre ++ patch.west ::
      (patch.fresh ++ patch.east :: patch.post) := patch.cut
  change patch.west = job.lo at left
  change patch.east = job.hi at right
  rw [left,right] at t
  simp only [List.append_assoc,List.singleton_append];exact t

theorem prior_link (ok : Intact job g) {v : Loc}
    (seq : job.data.lane b = us₀ ++ v::cs) :
    ∃ row, g.lookup v.addr = some row ∧ row 3 = last us₀ ∧ row 2 = .ptr v.cache := by
  obtain ⟨_,lk,_,point,prev,_⟩ :=
    (front_pinned job.post (base:=job.ext) (fun _ _ h => h) b).links _ _ _ seq
  exact ⟨_,(ok b v (by simp [seq])).1.trans lk,prev,point⟩

theorem whole (ok : Intact job g) (legal : J.Legal) :
    ∃ row, g.lookup job.hi.addr = some row ∧
      Candidate.Segment g (.ptr job.lo.addr) (row 3) (frontSource job.post).patch.fresh.reverse := by
  obtain ⟨pre,post,seq⟩ := source job legal
  obtain ⟨row,lk,prev,_⟩ := prior_link ok seq
  have seg := segment_old ok seq
  rw [endof,←prev] at seg
  exact ⟨row,lk,seg⟩

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
