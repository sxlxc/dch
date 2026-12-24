module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardRenew
import Mathlib.Tactic

/-! Retained records admit the old guards throughout the edited interior and exterior. -/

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


open DisjointCoreCreate Relabel Refine
namespace GuardLift

variable {z : SiteData} {d : Bool} {e : BoundRec} {x x' : Data} {tags : Links}
  {v : Loc} {vs : List Loc} {w : Option Loc} {rt : Option ℕ} {c : Cut}


open Historical Exchange PhysMergerStep
open Launch (oldInner oldOuter edited family)
variable {S V T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable S}
  {view : SpliceView} {l r : SiteEnd S V H} {high : Bool}

open Stamp
open SplitterFast (fastSplitter)
open CertRefine
variable {a₀ : SiteEnd S V H} {U W : Finset Point} {L : Finset Shortcut} {n : ℕ}
  {old : ProtectedColoring n} {blue red : Option Point} {r₀ : Exchange.Record tab V H}
  {us : List (SiteInput S)} {ws : List (SiteInput U)}

variable {g : Heap} {z' : SiteData} {u' : Loc} {ℓ ℓ' : Line} {e' : BoundRec}
  {w' : Option Loc} {c' : Cut}

private theorem exit_unique {line : Line} {u v : Point}
    (first : line.exitAt τ u) (second : line.exitAt τ v) : u = v := by
  obtain ⟨p,mp,test⟩ := first
  obtain ⟨q,mq,test'⟩ := second
  obtain rfl := Option.some.inj ((show line.hitA = some p from mp).symm.trans mq)
  cases eq : line.hitB with
  | none =>
    rw [eq] at test test'
    obtain ⟨x,y⟩ := test
    obtain ⟨x',y'⟩ := test'
    rw [x] at y
    rw [x'] at y'
    exact Prod.ext (x.trans x'.symm) (y.trans y'.symm)
  | some t =>
    rw [eq] at test test'
    exact test.2.symm.trans test'.2

/-- The two shadow colors depend only on the stored facing line, even
when different certificates justify using that line. -/
theorem common_exit {a : SiteEnd S V H} {b : SiteEnd U W L} {high : Bool} {bound : BoundRec}
    (left : bound.matches τ high a) (right : bound.matches τ high b) :
    (if high then a.blueExit else a.redExit) = (if high then b.blueExit else b.redExit) := by
  cases a <;> cases b
  case selected.selected =>
    obtain ⟨_,_,l,ml,_,_,first⟩ := left
    obtain ⟨_,_,r,mr,_,_,second⟩ := right
    obtain rfl := Option.some.inj ((show bound.line = some l from ml).symm.trans mr)
    have eq := exit_unique first second
    cases high <;> exact congrArg some eq
  case selected.equality => exact Kind.noConfusion (left.1.symm.trans right.1)
  case equality.selected => exact Kind.noConfusion (left.1.symm.trans right.1)
  case equality.equality => rfl

theorem candidate_rows (points : List Point) (mem : ∀ p ∈ points, p ∈ upperVertices S) :
    ∃ rows : List (SiteInput S), rows.map SiteInput.p = points := by
  induction points with
  | nil => exact ⟨[], rfl⟩
  | cons p ps ih =>
    obtain ⟨ys,rfl⟩ := ih fun _ m => mem _ (.tail _ m)
    exact ⟨⟨p,(VertexRays.exists_at (mem p List.mem_cons_self)).some⟩ :: ys,rfl⟩

theorem recede (sub : upperClosure U ⊆ upperClosure S)
    (old : Guards τ S V H z) (before : History.Corresponds τ r₀ z) :
    Guards τ U W L z := by
  intro held
  obtain ⟨c,cl,guard⟩ := old held
  obtain ⟨us,pts⟩ := candidate_rows (S:=S) (z.inner.map (Loc.eval τ)) (by
    rw [before.points]
    exact fun _ m => mem_upperChain.mp (List.mem_filter.mp m).1)
  have prior := guard _ _ before.low before.high us pts
  refine ⟨c,cl,?_⟩
  intro l r lo hi ws eq
  have a : r₀.lo.redExit = l.redExit := common_exit before.low lo
  have b : r₀.hi.blueExit = r.blueExit := common_exit before.high hi
  rw [←a,←b]
  exact tests sub prior (pts.trans eq.symm)

theorem exterior (src : GuardedArchive job.x I K) :
    ∀ᶠ τ in levels, ∀ d, ∀ z ∈ job.data.archive d, z.owner = none →
      ∀ V H, Guards τ ((painted τ J G).side d).toFinset V H z := by
  obtain ⟨_,_,slab⟩ := job.post.slab
  filter_upwards [job.ordered,src,History.from_logical slab.logical (!b)] with τ pair guarded history
  obtain ⟨ctx,_⟩ := pair
  intro d z m own V H
  have mz := (ArchiveNames.old_site m).1
  by_cases db : d = b
  · subst d
    obtain ⟨paired⟩ := history
    rw [Bool.not_not] at paired
    have mr : z ∈ History.plain job.x b := List.mem_filter.mpr ⟨Data.mem_serial.mpr mz,by simp [own]⟩
    obtain ⟨r,_,row⟩ := SpineCore.Seek.row_of paired.ordinary mr
    exact recede ctx.fr.shrink (guarded _ _ mz own _ _) row
  have other : d = !b := by cases d <;> cases b <;> first | contradiction | rfl
  subst d
  have prior := guarded _ _ mz own V H
  rw [Ticket.unchanged ctx] at prior
  exact prior

end GuardLift
end DCH.Unified.Merger.PhysMergerFinal.Finish
