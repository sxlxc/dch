module
public import DCH.Unified.Merger.PhysMergerFinal.WireToBack.Ports
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.WireToBack
open PointerMachine HeapFrame MergerBands
open BackChain (BackChainWidth)
open CrossingWire (WireStore wireCrossingsRoutine wireArgs eventHeap)
open GuardWindowBridge.Schedule (Event headE)
open TieBookWrapper (Heap)
open FingerTree24Mut (Step)
set_option maxRecDepth 2048

def copyWire (pair : Fin BackChainWidth × Fin 24) : Step WireToBackWidth 10 :=
  .copy (wirePort pair.2) (backPort pair.1)

def routeStep : Step WireToBackWidth 10 := Step.seqList (wireRoutes.map copyWire)
def routeWireToBack : Routine WireToBackWidth 10 := routeStep.toRoutine (wirePort 8)

/-- The copy sequence and the two jumps connecting it to its neighbors. -/
def routeCost := 1 + routeStep.cost + 1
def wireCost (es : List Event) := 88 * es.length + 1

theorem routeCost_eq : routeCost = 15 := rfl

def postTwoPhaseRoutine (flip : Bool) : Routine WireToBackWidth 10 :=
  .seq (wirePort 8) (RegisterMap.program wireCrossingsRoutine (Banks.right BackChainWidth 24))
    (.seq (wirePort 8) routeWireToBack (BackChain.backHalfRoutine flip |>.bank 24))

def postTwoPhaseStore (es : List Event) (d f : Heap) (back : Fin BackChainWidth → Word) :
    Store WireToBackWidth 10 :=
  Banks.store back (wireArgs (headE es) (d ∪ (eventHeap es ∪ f))).reg (d ∪ (eventHeap es ∪ f))

private theorem putBack {m n : ℕ} (a : Fin m → Word) (b : Fin n → Word) (h : Heap)
    (dst : Fin m) (w : Word) :
    (Banks.store a b h).put (Fin.castAdd n dst) w = Banks.store (Function.update a dst w) b h := by
  apply congrArg (fun reg => Store.mk reg h)
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · by_cases eq : j = dst
    · subst j; simp
    · have ne : Fin.castAdd n j ≠ Fin.castAdd n dst := fun h => eq (Fin.castAdd_inj.mp h)
      simp [eq, ne]
  · have ne : Banks.right m n j ≠ Fin.castAdd n dst := by
      intro eq
      have val := congrArg Fin.val eq
      change m + j.val = dst.val at val
      omega
    change ((Banks.store a b h).put (Fin.castAdd n dst) w).reg (Banks.right m n j) = _
    simp [Store.put, ne]

private def copyWords (wire : Fin 24 → Word) (back : Fin BackChainWidth → Word)
    (pair : Fin BackChainWidth × Fin 24) : Fin BackChainWidth → Word :=
  Function.update back pair.1 (wire pair.2)

private theorem copy_exec (wire : WireStore) (back : Fin BackChainWidth → Word)
    (xs : List (Fin BackChainWidth × Fin 24)) :
    (Step.seqList (xs.map copyWire)).exec (Banks.store back wire.reg wire.heap) =
      some (Banks.store (xs.foldl (copyWords wire.reg) back) wire.reg wire.heap) := by
  have one (pair) (dst) : (copyWire pair).exec (Banks.store dst wire.reg wire.heap) =
      some (Banks.store (copyWords wire.reg dst pair) wire.reg wire.heap) := by
    simp [copyWire, Step.exec, wirePort, backPort, putBack, copyWords]
  induction xs generalizing back with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => exact one x back
    | cons y ys =>
      change ((copyWire x).exec _).bind (Step.seqList ((y :: ys).map copyWire)).exec = _
      rw [one, Option.bind_some, ih]
      rfl

private theorem copies_eq (wire : Fin 24 → Word) (back dst : Fin BackChainWidth → Word)
    (xs : List (Fin BackChainWidth × Fin 24))
    (preloaded : ∀ i, (∀ pair ∈ xs, pair.1 ≠ i) → back i = dst i)
    (live : ∀ pair ∈ xs, wire pair.2 = dst pair.1) :
    xs.foldl (copyWords wire) back = dst := by
  induction xs generalizing back with
  | nil => exact funext fun i => preloaded i (by simp)
  | cons x xs ih =>
    apply ih
    · intro i off
      by_cases eq : i = x.1
      · subst i; simpa [copyWords] using live x List.mem_cons_self
      · rw [copyWords, Function.update_of_ne eq]
        exact preloaded i fun pair m => (List.mem_cons.mp m).elim (by rintro rfl; exact Ne.symm eq) (off pair)
    · exact fun pair m => live pair (List.mem_cons_of_mem _ m)

theorem routeWireToBack_runs (wire : WireStore) (back dst : Fin BackChainWidth → Word)
    (preloaded : ∀ i, (∀ pair ∈ wireRoutes, pair.1 ≠ i) → back i = dst i)
    (live : ∀ pair ∈ wireRoutes, wire.reg pair.2 = dst pair.1) :
    routeWireToBack.Runs (Banks.store back wire.reg wire.heap)
      (Banks.store dst wire.reg wire.heap) routeStep.cost wire.size := by
  have go := copy_exec wire back wireRoutes
  rw [copies_eq wire.reg back dst wireRoutes preloaded live] at go
  change routeWireToBack.Runs _ _ _ (Banks.store back wire.reg wire.heap).size
  simpa only [routeWireToBack, show routeStep.allocs = 0 from rfl, Nat.add_zero] using
    (Step.sound routeStep (wirePort 8) go).1

end DCH.Unified.Merger.PhysMergerFinal.WireToBack
