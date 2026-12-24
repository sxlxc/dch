module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Edges
public import DCH.Unified.Merger.DisjointCoreWindow.JoinCredit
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



open PacketSite SplitterFast Splitter Splitter.ClosedTree
open FingerTree24Mut (Item)
open FingerTree24SplitJoin (Rep)
variable {x : SiteData} {a f : Heap} {u y : ArchivePath.State}
  {c : ProtectedColoring x.entries.length}


open DisjointCoreCreate.Payload (Path entry key)
open FingerTree24Mut (Step)
open CertRefine
variable {vs : List Loc} {b : Heap} {left right : Bool} {w : SiteData} {r : ℝ}


def HasEdge (used : Bool) (x : SiteData) : Prop :=
  if used then Exposed x else x.entries = [] ∧ x.storage = ∅

def takeSide (used : Bool) : Routine 124 10 :=
  if used then resumeTree else
    (Step.seqList [Step.clear 0,Step.clear 24,Step.clear 25]).toRoutine 8

structure Opened (u y : ArchivePath.State) (x : SiteData) (f a : Heap) (p : ℕ) : Prop where
  part : Split y.heap a f
  tree : Rep (y.reg 0) (y.reg 24) (y.reg 25) x.entries p a
  keep : ∀ i : Fin 124, 32 ≤ i.val → y.reg i = u.reg i
  cost : fastSplitter.openPhi x.entries p ≤ x.splitterPhi + K_step*8

theorem takeSide_runs (edge : HasEdge left x) (sp : Split u.heap x.storage f)
    (pos : u.reg 0 = x.handle) :
    ∃ y a p, (takeSide left).Runs u y 27 u.size ∧ Opened u y x f a p := by
  cases left
  · obtain ⟨nil,empty⟩ := (show x.entries = [] ∧ x.storage = ∅ from edge)
    let step : Step 124 10 := Step.seqList [.clear 0,.clear 24,.clear 25]
    let y := ((u.put 0 .nil).put 24 .nil).put 25 .nil
    have run := (Step.sound step 8 (show step.exec u = some y by rfl)).1
    rw [empty] at sp
    refine ⟨y,∅,0,run.mono (by decide) le_rfl,sp,.inl ⟨rfl,rfl,rfl,nil,rfl,rfl⟩,?_,?_⟩
    · intro i h
      simp [y,Store.put,show i ≠ 0 by omega,show i ≠ 24 by omega,show i ≠ 25 by omega]
    change openPhi _ _ ≤ _
    rw [nil,openPhi_nil]
    omega
  obtain ⟨y,a,p,m,run,rel,tree,bound,eq⟩ := exposed_runs edge sp pos
  exact ⟨_,_,_,run,rel.split,tree,rel.keep,le_trans eq.le
    (Nat.add_le_add_left (Nat.mul_le_mul_left K_step bound) _)⟩

def carryLeft : Step 124 10 := .seqList [.copy 0 37,.copy 24 38,.copy 25 39,.copy 32 0]

def carryRight : Step 124 10 := .seqList [
  .copy 0 40,.copy 24 41,.copy 25 42,.copy 33 0,.copy 34 1,.copy 35 2]

def unwrapPair (left right : Bool) : Routine 124 10 :=
  .seq 8 (.seq 8 (takeSide left) (carryLeft.toRoutine 8))
    (.seq 8 (takeSide right) (carryRight.toRoutine 8))

structure Prepared (u y : ArchivePath.State) (x w : SiteData) (f : Heap) : Prop where
  ptr : y.reg 0 = u.reg 33
  end_ : y.reg 1 = u.reg 34
  radius : y.reg 2 = u.reg 35
  trees : ∃ a b m n, Split y.heap (a ∪ b) f ∧ a.Disjoint b ∧
    Rep (y.reg 37) (y.reg 38) (y.reg 39) x.entries m a ∧
    Rep (y.reg 40) (y.reg 41) (y.reg 42) w.entries n b ∧
    fastSplitter.openPhi x.entries m + fastSplitter.openPhi w.entries n ≤
      x.splitterPhi + w.splitterPhi + 2*(K_step*8)

theorem unwrapPair_runs (L : HasEdge left x) (R : HasEdge right w)
    (sp : Split u.heap x.storage (w.storage ∪ f)) (apart : w.storage.Disjoint f)
    (lo : u.reg 0 = x.handle) (hi : u.reg 32 = w.handle) :
    ∃ y, (unwrapPair left right).Runs u y 80 u.size ∧ Prepared u y x w f := by
  obtain ⟨s,a,p,run,A⟩ := takeSide_runs L sp lo
  let y := (((s.put 37 (s.reg 0)).put 38 (s.reg 24)).put 39 (s.reg 25)).put 0 (s.reg 32)
  have move := (Step.sound carryLeft 8 (show carryLeft.exec s = some y by rfl)).1
  obtain ⟨next,af⟩ := A.part.swap apart
  obtain ⟨t,b,q,go,B⟩ := takeSide_runs (u:=y) R next ((A.keep 32 (by decide)).trans hi)
  let d := (((((t.put 40 (t.reg 0)).put 41 (t.reg 24)).put 42 (t.reg 25)).put 0
      (t.reg 33)).put 1 (t.reg 34)).put 2 (t.reg 35)
  have finish := (Step.sound carryRight 8 (show carryRight.exec t = some d by rfl)).1
  have run' := Routine.seq_runs 8 (Routine.seq_runs 8 run move) (Routine.seq_runs 8 go finish)
  have e : y.size = s.size := rfl
  obtain ⟨out,bf⟩ := B.part.swap af
  have ⟨ab,af'⟩ := rows_disjoint_union_right.mp out.sep
  have part : Split d.heap (a ∪ b) f :=
    ⟨by change t.heap = _;rw [out.eq,Finmap.union_assoc],rows_disjoint_union_left.mpr ⟨af',bf⟩⟩
  refine ⟨d,run'.mono (by decide) (by rw [show carryLeft.allocs = 0 by rfl,show carryRight.allocs = 0 by rfl];have := run.output_size;have := go.output_size;omega),
    (B.keep 33 (by decide)).trans (A.keep 33 (by decide)),
    (B.keep 34 (by decide)).trans (A.keep 34 (by decide)),
    (B.keep 35 (by decide)).trans (A.keep 35 (by decide)),a,b,p,q,part,ab,?_,B.tree,?_⟩
  · change Rep (t.reg 37) (t.reg 38) (t.reg 39) _ _ _
    rw [B.keep 37 (by decide),B.keep 38 (by decide),B.keep 39 (by decide)]
    exact A.tree
  have := A.cost
  have := B.cost
  omega

end DCH.Unified.Merger.PhysMergerFinal.Border
