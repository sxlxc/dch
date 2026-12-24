module
public import DCH.Unified.Merger.SiteWorklistFast.Commit
public import DCH.Unified.Merger.SiteWorklistFast.Query
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklistFast
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open CertRefine hiding Row
open SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (firstPtr lastPtr values)
open SplitterFast (fastSplitter)
open SiteWorklist (Site SiteRow Kind Row State Code Micro Loaded pop push Regs Memory Machine bank
  view embed low seq branch embed_runs port_eq saved call_runs oracle cost load load_runs Ready
  weight mass reserve Context Projection Projected project projectCost project_runs Wires write
  putRow write_exec wiresR wiresL wiresOut forkStep paused fork_exec publish_exec eligible init
  archived archiveWires finish Atlas units mass_append reserve_append vertical)
open scoped Classical

variable {base f : Rows 10} {x : Site} {c : ProtectedColoring x.inner.length}

/-- Local invariant for the protected subdivision loop. The condition
ranges over all uncolored entries, independently of the machine's choice. -/
structure Rules (base : Rows 10) (valid : Site → Prop) : Prop where
  colors : ∀ x, valid x → ∀ a, Owns x a →
    ∃ c, Compatible x a c ∧ Ready base x c
  hit : ∀ x, valid x → ∀ c, Ready base x c → ∀ i, c.Uncolored i →
    ∀ m : Item, x.inner[i-1]? = some (m.key,m.payload) →
    x.leftUsed.toNat < i ∧ i + x.rightUsed.toNat ≤ x.inner.length ∧ ∃ v : Projection, v.Stored base m.payload ∧
      ∀ s p q j, valid (childL x i v s p j) ∧ valid (childR x i v s q)

inductive Change (base : Rows 10) (x : Site) : List Site → List Site → Prop
  | pause {c : ProtectedColoring x.inner.length} {s : State} {z : ℕ}
      (ready : Ready base x c) (covered : ∀ i, ¬c.Uncolored i) :
      Change base x [] [paused x s z]
  | split {c : ProtectedColoring x.inner.length} {s : State} {i p q j : ℕ}
      {v : Projection} {m : Item} (ready : Ready base x c)
      (hit : c.Uncolored i) (idx : x.inner[i-1]? = some (m.key,m.payload))
      (lo : x.leftUsed.toNat < i) (hi : i + x.rightUsed.toNat ≤ x.inner.length) (stored : v.Stored base m.payload) :
      Change base x [childL x i v s p j,childR x i v s q] []

def commit := branch 29 33 (embed (publish.toRoutine 33))
  (seq project (embed (forkStep.toRoutine 33)))

def protectedStepRoutine := seq (embed (pop.toRoutine 33)) (seq query commit)
def localFee (x : Site) := price x + projectCost + 80

structure Result (base : Rows 10) (valid : Site → Prop) (x : Site)
    (xs ys : List Site) (t : Memory) (z : ℕ) : Prop where
  step : ∃ kids bands, Change base x kids bands ∧
    (∀ k ∈ kids, valid k) ∧ reserve kids + reserve bands = z ∧
    Stacks base (view t) (kids++xs) (bands++ys)

end DCH.Unified.Merger.SiteWorklistFast
