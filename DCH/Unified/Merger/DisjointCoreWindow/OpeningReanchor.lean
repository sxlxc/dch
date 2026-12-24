module
public import DCH.Unified.Merger.DisjointCoreWindow.ReanchorRoutine
public import DCH.Unified.Merger.DisjointCoreWindow.OpeningRanges
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.Reanchor
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

open Overlay TreeSplitter DisjointCoreTwoPhase
variable {S V T : Finset Point} {H : Finset Shortcut} {τ : Params} {high : Bool}
  {e : SiteEnd S V H} {b : BoundRec} {v : Loc} {l old : Line}
  {h f : Heap} {s : Store R_win 10} {stop : Word} {lost : Bool}

theorem open_end {u : Updated T (discretize T H) H e} (prev : b.matches τ high e)
    (vertex : lost = true → v = b.vertex)
    (aligned : Aligned τ high (revised b lost v l) u) :
    OpenEnd τ high (revised b lost v l) u := by
  unfold Aligned at aligned
  unfold OpenEnd
  split at aligned
  next p eq => rw [eq];exact aligned
  next _ _ _ eq =>
    rw [eq]
    refine ⟨aligned.1,aligned.2,?_⟩
    have inv := aligned.1
    have flag : lost = true := by
      cases lost
      · change b.kind = .inverted at inv
        cases e <;> simp [BoundRec.matches] at prev <;> simp [prev.1] at inv
      rfl
    change v.eval τ = _
    rw [vertex flag]
    cases e <;> exact prev.2.1

/-- Reuse the previous source vertex on a lost crossing or selection. The
result supplies the vertex equality needed by the second phase. -/
theorem fresh_open_runs {lo hi : ℝ} (array : ColumnArray (UpperChain (discretize T H)))
    (model : RoofSite S T (discretize T H) H lo hi) (range : e.point.1 ∈ Set.Icc lo hi)
    (valid : array.Valid e.point.1)
    (shrink : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) H)
    (prev : b.matches τ high e)
    (test : lost = decide ((array.vertical e.point.1).2 < e.point.2))
    (ready : Ready s h f b old stop v l lost)
    (vertex : lost = true → v = b.vertex)
    (hit : ∀ u : Updated T (discretize T H) H e,
      u.current.inversions = lost.toNat → Contact τ high b v old l u) :
    ∃ t g, ∃ u : Updated T (discretize T H) H e, routine.Runs s t 24 s.size ∧
      Split t.heap g f ∧ g.keys = h.keys ∧
      g.lookup b.addr = some (boundRow (revised b lost v l) stop) ∧
      g.lookup l.addr = some (lineRow l) ∧ OpenEnd τ high (revised b lost v l) u ∧
      ∀ i, i ≠ b.addr → i ≠ l.addr → g.lookup i = h.lookup i := by
  obtain ⟨t,g,u,go,sp,eq,rd,ln,aligned,keep⟩ :=
    fresh_runs array model range valid shrink prev test ready hit
  exact ⟨t,g,u,go,sp,eq,rd,ln,open_end prev vertex aligned,keep⟩

end DCH.Unified.Merger.DisjointCoreWindow.Reanchor
