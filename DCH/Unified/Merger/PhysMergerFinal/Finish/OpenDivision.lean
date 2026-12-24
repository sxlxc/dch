module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPacketPath
import Mathlib.Tactic

/-! Splitting the backwards packet walk at the edited edge of a new equality. -/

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

variable {us₀ bs cs : List Loc} {e : EdgeEquality (edited job τ) (oldInner job τ) (job.x.family τ (!b))} {x : Exact.Query} {w₀ : Word}


def leftSide (τ : Params) (x : ℝ) (items : List Loc) :=
  items.filter (fun v => decide ((v.eval τ).1 ≤ x))

def rightSide (τ : Params) (x : ℝ) (items : List Loc) :=
  items.filter (fun v => decide (x ≤ (v.eval τ).1))

theorem divided {v : Loc} {items : List Loc} {y : ℝ}
    (ord : items.Pairwise (fun u v => (u.eval τ).1 < (v.eval τ).1))
    (mv : v ∈ items) (lt : (v.eval τ).1 < y)
    (excluded : ∀ w ∈ items, (v.eval τ).1 < (w.eval τ).1 → y < (w.eval τ).1) :
    leftSide τ y items ++ rightSide τ y items = items ∧
      last (leftSide τ y items) = .ptr v.addr := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem mv
  obtain ⟨_,tail,before⟩ := List.pairwise_append.mp ord
  have pre : ∀ w ∈ p, (w.eval τ).1 < y :=
    fun w h => lt_trans (before w h v List.mem_cons_self) lt
  have post : ∀ w ∈ q, y < (w.eval τ).1 :=
    fun w h => excluded w (by simp [h]) ((List.pairwise_cons.mp tail).1 w h)
  have one : leftSide τ y p = p := List.filter_eq_self.mpr (fun w h => decide_eq_true (pre w h).le)
  have two : rightSide τ y q = q := List.filter_eq_self.mpr (fun w h => decide_eq_true (post w h).le)
  have none : rightSide τ y p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro w h
    simp [(pre w h).not_ge]
  have none' : leftSide τ y q = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro w h
    simp [(post w h).not_ge]
  unfold rightSide leftSide at *
  simp [one,two,none,none',lt.le,lt.not_ge,endof]


theorem through_packet {y : ℝ} {v : Loc}
    (ord : (us₀ ++ [lo] ++ bs ++ hi::cs).Pairwise
      (fun u v => (u.eval τ).1 < (v.eval τ).1))
    (above : (lo.eval τ).1 < y)
    (below : y < (hi.eval τ).1)
    (whole : leftSide τ y (us₀ ++ [lo] ++ bs ++ hi::cs) ++
        rightSide τ y (us₀ ++ [lo] ++ bs ++ hi::cs) = us₀ ++ [lo] ++ bs ++ hi::cs ∧
      last (leftSide τ y (us₀ ++ [lo] ++ bs ++ hi::cs)) = .ptr v.addr) :
    leftSide τ y bs ++ rightSide τ y bs = bs ∧
      last (us₀ ++ [lo] ++ leftSide τ y bs) = .ptr v.addr := by
  obtain ⟨key,high,_⟩ := List.pairwise_append.mp ord
  obtain ⟨low,_,_⟩ := List.pairwise_append.mp key
  have prior : ∀ w ∈ us₀ ++ [lo], (w.eval τ).1 < y := by
    intro w m
    rcases List.mem_append.mp m with m|m
    · exact lt_trans ((List.pairwise_append.mp low).2.2 w m _ List.mem_cons_self) above
    rw [List.mem_singleton.mp m];exact above
  have post : ∀ w ∈ hi::cs, y < (w.eval τ).1 := by
    intro w m
    rcases List.mem_cons.mp m with rfl|m
    · exact below
    exact lt_trans below ((List.pairwise_cons.mp high).1 w m)
  have one : leftSide τ y (us₀ ++ [lo]) = us₀ ++ [lo] :=
    List.filter_eq_self.mpr (fun w h => decide_eq_true (prior w h).le)
  have two : rightSide τ y (hi::cs) = hi::cs :=
    List.filter_eq_self.mpr (fun w h => decide_eq_true (post w h).le)
  have none : rightSide τ y (us₀ ++ [lo]) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro w h
    simp [(prior w h).not_ge]
  have none' : leftSide τ y (hi::cs) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro w h
    simp [(post w h).not_ge]
  unfold rightSide leftSide at *
  rw [List.filter_append,List.filter_append,one,none',List.append_nil,
    List.filter_append,List.filter_append,none,two,List.nil_append] at whole
  refine ⟨?_,whole.2⟩
  exact List.append_cancel_right (List.append_cancel_left
    (by simpa only [leftSide,rightSide,List.append_assoc] using whole.1 :
      us₀ ++ [lo] ++ ((leftSide τ y bs ++ rightSide τ y bs) ++ hi::cs) =
        us₀ ++ [lo] ++ (bs ++ hi::cs)))

theorem borders (first : First a target elapsed τ) (rim : Rim job τ g w₀ e x)
    (seq : job.data.lane b = us₀ ++ [job.lo] ++ (frontSource job.post).patch.fresh ++ job.hi::cs) :
    packetL job τ e.point.1 ++ packetR job τ e.point.1 = (frontSource job.post).patch.fresh ∧
      last (us₀ ++ [job.lo] ++ packetL job τ e.point.1) = .ptr x.c.addr := by
  have lane : ChainAt (job.data.lane b) τ (edited job τ) := first.pass.ctx.chains b
  have ord := upperChain_increasing (edited job τ)
  rw [←lane.order,List.pairwise_map] at ord
  have bound : (x.c.eval τ).1 < e.point.1 := by rw [rim.west];exact e.column.1
  have excluded (v) (m : v ∈ job.data.lane b) (gt : (x.c.eval τ).1 < (v.eval τ).1) :
      e.point.1 < (v.eval τ).1 := by
    have mem : v.eval τ ∈ upperVertices (edited job τ) := by
      rw [←mem_upperChain,←lane.order];exact List.mem_map_of_mem m
    rw [rim.west] at gt
    exact e.column.2.trans_le (e.edge.2.2.2 _ mem gt)
  have whole := divided ord rim.second.1 bound excluded
  rw [seq] at whole ord
  exact through_packet ord rim.current.1 rim.current.2 whole

theorem paths (first : First a target elapsed τ) (rim : Rim job τ g w₀ e x)
    {g' : Heap} (intact : Intact job g') (legal : J.Legal) :
    Candidate.Segment g' (.ptr job.lo.addr) (.ptr x.c.addr) (packetL job τ e.point.1).reverse ∧
    (∃ row, g'.lookup job.hi.addr = some row ∧
      Candidate.Segment g' (.ptr x.c.addr) (row 3) (packetR job τ e.point.1).reverse) := by
  obtain ⟨pre,post,seq⟩ := source job legal
  obtain ⟨parts,stop⟩ := borders first rim seq
  rw [←parts,←List.append_assoc] at seq
  obtain ⟨row,lk,prev,_⟩ := prior_link intact seq
  have before := segment_old (us₀:=pre ++ [job.lo]) (bs:=packetL job τ e.point.1)
    (cs:=packetR job τ e.point.1 ++ job.hi::post) intact (by rw [seq,List.append_assoc _ _ (job.hi::post)])
  have after := segment_old intact seq
  rw [stop,endof] at before
  rw [←prev,stop] at after
  exact ⟨before,row,lk,after⟩

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
