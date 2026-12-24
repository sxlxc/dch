module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Demand
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}


open Start
open MergerCharges CertRefine
variable {x : Data} {sd : Bool} {h base : Heap} {loc : Point → Loc}
  {v t : State} {m B limit k : ℕ} {a b : Contact.Bank} {z : Forward.Aux} {r : Forward.Scratch}

open SplitterFast (fastSplitter)
open FingerTree24Mut (Step)
open Forward (columns)
variable {lo hi : Loc} {g : Heap} {z₀ : SiteData}
  {l d : BoundRec} {vs : List Loc} {handle : Word} {phi : ℕ}


open TwoPhaseEngine.Cursor (Marked Walk along Model Physical)
open Set
variable {u w : Loc} {n : ℕ}
local notation "outer" => UpperChain (discretize T H)
local notation "count" => DCH.Merger.closedColumns

variable {c e : ℝ} {u' w' : Loc}
open DisjointCoreBack DCH.Merger.Physical BridgeCode
variable {I J : Inputs} {b₀ : Bool} {pivot : Point} {L : List Point}
  {old new : Finset Point} {ys : List SiteData} {cost : ℕ}

structure Awaiting (x : Data) (sd : Bool) (h base : Heap) (τ : Params)
    (v : State) (j : Refine.Job S T H) (u w : Loc) : Prop where
  staged : Ports v j.z.lo j.z.hi u w j.z.handle
  payload : Payload v base j.z.lo j.z.hi j.z.storage
  low : ReadBound x sd h v.heap j.z.lo
  high : ReadBound x sd h v.heap j.z.hi
  tree : ∃ c, fastSplitter.closed j.z.handle j.z.entries c j.z.splitterPhi j.z.storage
  guards : Stamp.Guards τ S T H j.z
  pending : Pending x sd τ j
  flanks : Refine.Flanks j
  model : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1
  above : Above (discretize T H) j

theorem Awaiting.started (cell : Awaiting x sd h base τ v j u w)
    (eq : t.heap = v.heap) (newPorts : Ports t j.z.lo j.z.hi lo hi j.z.handle)
    (covered : Reach x sd τ j lo hi) : StartCell x sd h base τ t j lo hi := by
  have pay := cell.payload
  refine ⟨newPorts,⟨?_,?_,?_,?_⟩,?_,?_,cell.tree,cell.guards,covered,
    cell.pending,cell.flanks,cell.model,cell.above⟩
  all_goals rw [eq]
  · exact pay.space
  · exact pay.storage
  · exact pay.low
  · exact pay.high
  · exact cell.low
  exact cell.high

def execute (sd : Bool) : Forward.Hardware :=
  .seq Forward.guard (Forward.bank (stretch radius)) (launch sd)

theorem execute_runs (data : Ribbon.Scanner x sd τ h S T H loc)
    (access : Ribbon.Locator x (!sd) τ loc)
    (inj : Forward.Unique (x.lane (!sd)))
    (inc : Seed.Contains h base)
    (cells : ∀ i, Awaiting x sd h base τ v (target sd i l d vs handle phi g p q s) u w)
    (route : Route x sd h radius u w lo hi)
    (reach : Reach x sd τ (target sd 0 l d vs handle phi g p q s) lo hi)
    (room : v.size+1 ≤ limit) (cap : demand base x sd S ≤ limit)
    (search : Bool → Update.Query) (frame : CandidateFrame tab p.point q.point s.rows)
    (a b : Contact.Bank) (z : Forward.Aux) (r : Forward.Scratch) :
    ∃ o i ys n, (execute sd).Runs (Forward.load v a b z r) o (1160+n) limit ∧
      let j := target sd i l d vs handle phi g p q s
      Output τ base tab j (RegisterMap.gather pins o) ys ∧
      Bill τ j W (columns (x.lane (!sd)) τ lo hi).length n ys ∧ Carries x sd [j] ys := by
  have keep : Seed.Contains h v.heap := fun _ _ m =>
    (cells 0).payload.space.keep _ _ (inc _ _ m)
  obtain ⟨t,move,eq,ports⟩ :=
    stretch_runs (cells 0).staged (route.left.mono keep) (route.right.mono keep)
  have ready (i) : StartCell x sd h base τ t (target sd i l d vs handle phi g p q s) lo hi := by
    apply (cells i).started eq ports
    exact ⟨reach.first,reach.last,reach.west,reach.east,reach.low,reach.high⟩
  have sz : t.size = v.size := congrArg (fun a : Heap => a.keys.card) eq
  obtain ⟨o,i,ys,n,run,output,bill⟩ := launch_runs (W:=W) data access data.clipped.1.lane
    inj inc ready (by rw [sz];exact room)
    (fun i => (demand_bound (cells i).pending lo hi).trans cap) search frame a b z r
  have walk := Forward.bank_runs a b z r move
  refine ⟨o,i,ys,n,(Routine.seq_runs Forward.guard walk run).mono ?_
    (max_le ((Nat.le_succ _).trans room) le_rfl),output,bill⟩
  unfold radius
  omega

def Solved (x : Data) (sd : Bool) (τ : Params) (j : Refine.Job S T H)
    (k : ℕ) (o : Forward.Memory) (ys : List SiteData) (n : ℕ)
    (tab : CandidateTable S) (base : Heap) : Prop :=
  Output τ base tab j (RegisterMap.gather pins o) ys ∧ (Pending x sd τ j ∧ ∀ z ∈ ys, z.owner = none) ∧
  (Carries x sd [j] ys ∧ ∀ z ∈ ys, ∀ V L, Stamp.Guards τ S V L z) ∧
  ∀ {I J : Inputs} {b : Bool} {pivot : Point} {L : List Point} {old new : Finset Point},
    LegalReplace I b pivot L → J = I.replace b pivot L →
    S = (J.side sd).toFinset → T = (J.side (!sd)).toFinset →
    (∀ z ∈ upperVertices S, z.1 ∈ Ioo j.a.point.1 j.d.point.1 → z ∉ old) →
    RecordsSelections τ ys new →
    ∃ A, consumedOrigins I J L old new sd A ∧
      TreeBill (archiveReserve [j.z]) (archiveReserve ys) n
        (refineRate * (1+(k+(A.card+L.length)))) ∧
      ys.length ≤ 1 + (A.card + L.length)

private theorem unowned {ys : List SiteData} (ok : List.Forall₂ (Refine.Matches τ) bs ys) :
    ∀ z ∈ ys, z.owner = none := by
  induction ok with
  | nil => simp
  | @cons b y _ _ row _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_,ih⟩
    cases b with
    | inverted => contradiction
    | normal => exact row.2.2.2.1

private theorem locked {ys : List SiteData} (ok : List.Forall₂ (Refine.Matches τ) bs ys) :
    ∀ z ∈ ys, ∀ V L, Stamp.Guards τ S V L z := by
  induction ok with
  | nil => simp
  | @cons b y _ _ row _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_,ih⟩
    cases b with
    | inverted => contradiction
    | normal => exact row.2.2.2.2

theorem solved {o : Forward.Memory}
    (output : Output τ base tab j (RegisterMap.gather pins o) ys)
    (evidence : Bill τ j W B n ys ∧ Carries x sd [j] ys)
    (cell : Awaiting x sd h base τ v j u w)
    (zone : OpeningSpan T H j.a.point.1 j.d.point.1 c e k)
    (bound : B ≤ 204+2*k) : Solved x sd τ j k o ys (1160+n) tab base :=
  by
    obtain ⟨bill,carry⟩ := evidence
    refine ⟨output,⟨cell.pending,?_⟩,⟨carry,?_⟩,fun legal edit src tgt empty record =>
      bill.total cell.model cell.above cell.pending.ordered legal edit src tgt empty record zone bound⟩
    all_goals obtain ⟨bs,_,rows,_,_,_,order,ok,_⟩ := bill.trace
    all_goals intro z mz
    · exact unowned ok _ (order.symm.subset mz)
    exact locked ok _ (order.symm.subset mz)

end DCH.Unified.Merger.PhysMergerFinal.Border
