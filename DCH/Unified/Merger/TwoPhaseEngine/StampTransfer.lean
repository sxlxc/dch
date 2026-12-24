module
public import DCH.Unified.Merger.TwoPhaseEngine.StampColors
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront
open DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp PhysMergerStep Historical Overlay Filter SideQueue Opening
open SplitterFast (fastSplitter)
open scoped Classical

namespace Stamp

variable {S V T U : Finset Point} {H L K : Finset Shortcut}
  {a d : SiteEnd S V H} {rows : List (SiteInput S)} {τ : Params}
  {z : SiteData} {old c : ProtectedColoring z.entries.length} {red blue : Option Point}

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
theorem same_exit {b : SiteEnd S T K} {high : Bool} {bound : BoundRec}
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

theorem same_colors {other : List (SiteInput S)}
    (bits : ExactColors (z:=z) rows red blue c)
    (eq : rows.map SiteInput.p = other.map SiteInput.p) :
    ExactColors (z:=z) other red blue c := by
  have len := congrArg List.length eq
  simp only [List.length_map] at len
  refine ⟨len.symm.trans bits.1,?_⟩
  intro i hi
  have pos : i < rows.length := len.symm ▸ hi
  have p : rows[i].p = other[i].p := by
    simpa [List.getElem?_map,hi,pos] using congrArg (fun xs => xs[i]?) eq
  obtain ⟨left,right⟩ := rows[i].ray.directions_congr other[i].ray p
  rw [bits.2 i pos]
  refine congrArg₂ Prod.mk (decide_eq_decide.mpr ?_) (decide_eq_decide.mpr ?_)
  · simp only [siteRed,rightShadowTest,left,p]
  simp only [siteBlue,leftShadowTest,right,p]

/-- Any matching exact coloring from a previous query gives the two
guard tests for the same descriptors. The facing chain may change. -/
theorem Guards.of_exact
    (tree : fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage)
    (low : z.lo.matches τ false a) (high : z.hi.matches τ true d)
    (points : rows.map SiteInput.p = z.inner.map (Loc.eval τ))
    (bits : ExactColors (z:=z) rows a.redExit d.blueExit c) :
    Guards τ S T K z := by
  refine fun _ => ⟨c,tree,?_⟩
  intro a' d' lo hi other pts
  have red : a.redExit = a'.redExit := same_exit low lo
  have blue : d.blueExit = d'.blueExit := same_exit high hi
  rw [←red,←blue]
  exact (guards_iff (same_colors bits (points.trans pts.symm))).mpr ⟨le_rfl,le_rfl⟩

theorem Guards.paused {root : Word} {phi : ℕ} {g : Heap}
    (tree : fastSplitter.closed root z.entries c phi g)
    (low : z.lo.matches τ false a) (high : z.hi.matches τ true d)
    (points : rows.map SiteInput.p = z.inner.map (Loc.eval τ))
    (bits : ExactColors (z:=z) rows a.redExit d.blueExit c) :
    Guards τ S T K (Archive.suspend z root phi g) :=
  Guards.of_exact (c:=c) tree low high points bits

theorem Guards.shrinks (guards : Guards τ S V H z)
    (joined : Opening.Retained z)
    (low : z.lo.matches τ false a) (high : z.hi.matches τ true d)
    (points : rows.map SiteInput.p = z.inner.map (Loc.eval τ))
    (bits : ExactColors (z:=z) rows a.redExit d.blueExit c) :
    ∃ prev, fastSplitter.closed z.handle z.entries prev z.splitterPhi z.storage ∧
      prev.Shrinks c := by
  obtain ⟨prev,tree,tests⟩ := guards joined
  exact ⟨prev,tree,(guards_iff bits).mp (tests _ _ low high _ points)⟩

end Stamp

variable {n : ℕ} {I J : Inputs} {K G : Finset Point} {b flip : Bool}
  {p : Point} {xs : List Point} {f : Heap} {τ : Params}
  {scan : StageSource n I J K G b flip p xs f} {e : EngineInput τ scan}
  {v : Opening.Mem} {y : State} {hist : List (Bool × SiteData)}
  {m : ℕ} {gone : Finset ℕ} {z : SiteData} {T S : Finset Point} {H : Finset Shortcut}

theorem OpenOrder.guard_history (order : OpenOrder e v y hist m gone)
    (guards : ∀ z ∈ scan.x.archive (!b), z.owner = none →
      Stamp.Guards τ ((painted τ J G).side (!b)).toFinset
        ((painted τ I K).side b).toFinset (scan.x.family τ b) z) :
    OpeningHistory τ e.w.faces.part.live (hist.map Prod.snd) := by
  refine (order.transfer e rfl rfl).2 (Stamp.joinedColors _ e.aligned ?_)
  intro z mz
  obtain ⟨archive,plain,_⟩ := e.toSlab.archive mz
  have live := (e.live z ((collect e.rows).symm.subset (List.mem_append_left _ mz))).2
  exact ⟨live.length,guards _ archive plain⟩

theorem OpenOrder.retained_guards (order : OpenOrder e v y hist m gone)
    (guards : ∀ z ∈ scan.x.archive (!b), z.owner = none → Stamp.Guards τ S T H z)
    (mem : z ∈ stream false hist) (closed : z.closed = true) :
    Stamp.Guards τ S T H z := by
  obtain ⟨_,batch⟩ := order.opened
  obtain ⟨_,old,_,_,_,_,ch,_⟩ := batch.source mem
  obtain ⟨orig,mz,rfl⟩ := List.mem_map.mp old
  obtain ⟨archive,plain,_⟩ := e.toSlab.archive mz
  rw [ch.retained closed]
  exact guards orig archive plain

end DCH.Unified.Merger.TwoPhaseEngine
