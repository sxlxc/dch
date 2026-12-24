module
public import DCH.Unified.Merger.TwoPhaseEngine.AccessFrame
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedBudget
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}


namespace Refine
open CertRefine Archive
open SplitterFast (fastSplitter)

variable {S T : Finset Point} {H : Finset Shortcut} {a d : SiteEnd S T H}
  {z : SiteData} {c : ProtectedColoring z.entries.length} {u : PayloadState S}
  {query : PayloadQuery u a d} {s' t : State} {g h : Heap} {x : Data}
  {l lowWord highWord w prev next : Word} {n : ℕ}

theorem inspect_eq (query : PayloadQuery u a d)
    (bits : ExactColors (z:=z) u.rows.items a.redExit d.blueExit c)
    (i : ℕ) (hi : i < u.rows.size) : c.inspect (i+1) = query.colors.inspect (i+1) := by
  have eq := bits.2 i (by simpa using hi)
  rw [OracleArray.Slice.atIndex] at eq <;> try exact hi
  exact eq.trans (((u.rows.get i hi).test_eq a.redExit d.blueExit).symm.trans (query.bits i hi))

theorem free_iff (query : PayloadQuery u a d)
    (bits : ExactColors (z:=z) u.rows.items a.redExit d.blueExit c) (i : ℕ) :
    c.Uncolored i ↔ query.colors.Uncolored i := by
  have len : u.rows.size = z.entries.length := by simpa using bits.1
  cases i with
  | zero => simp [ProtectedColoring.Uncolored]
  | succ i =>
    by_cases hi : i < u.rows.size
    · have eq := inspect_eq query bits i hi
      simp only [ProtectedColoring.inspect,Prod.mk.injEq,decide_eq_decide] at eq
      unfold ProtectedColoring.Uncolored
      omega
    exact iff_of_false (fun h => by have := h.real;omega) (fun h => by have := h.real;omega)

/-- The paused logical query rules out the divide branch. No child
paths are needed in this case, including for nonempty covered trees. -/
theorem pause_input (pause : PayloadPause query)
    (bits : ExactColors (z:=z) u.rows.items a.redExit d.blueExit c)
    {lane : List Loc} (frame : Access.Frame t lane z prev next lowWord highWord w g)
    (shrink : z.closed = true → ∃ old, fastSplitter.closed z.handle z.entries old
      z.splitterPhi z.storage ∧ old.Shrinks c)
    (oracle : SplitterIO.Oracle shadowOracle coreOracleCost g (Shadow.lineWord (facingLine z.lo))
      (Shadow.lineWord (facingLine z.hi)) z.entries c) :
    Access.ProbeInput t z prev next lowWord highWord w c g 0 lane := by
  refine ⟨frame.cur,frame.closed,frame.zero,frame.tail,?_,frame.split,frame.detached,
    frame.head,oracle,?_⟩
  · have stored := frame.tree
    split at stored
    next yes =>
      rw [ite_eq_left yes]
      exact shrink yes
    next no => rwa [ite_eq_right no]
  intro i _ free
  exact (pause.covered i ((free_iff query bits i).mp free)).elim

end Refine

end DCH.Unified.Merger.TwoPhaseEngine
