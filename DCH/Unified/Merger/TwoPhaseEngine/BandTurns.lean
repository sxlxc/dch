module
public import DCH.Unified.Merger.TwoPhaseEngine.FoldShape
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Second
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
local notation "B" => SiteBand S T H

def nextFeed : B → Bool
  | .ordinary (.normal _ (.equality _)) => true
  | _ => false

/-- A forward equality borders a reverse block. The other internal
boundaries of a forward run are selected points. -/
def Turns : List B → Prop
  | [] => True
  | b::bs => Second.Direction.first bs (nextFeed b) = nextFeed b ∧ Turns bs

def Plain (τ : Params) : B → SiteData → Prop
  | .ordinary (.normal a d), z => z.owner = none ∧ z.lo.matches τ false a ∧ z.hi.matches τ true d
  | _, _ => False

theorem Plain.turn {a d : SiteEnd S T H} {z : SiteData}
    (ok : Plain τ (.ordinary (.normal a d)) z) :
    switch false z = nextFeed (.ordinary (.normal a d)) := by
  obtain ⟨_,_,high⟩ := ok
  cases d <;> simp [switch,nextFeed,high.1]

end Second

end DCH.Unified.Merger.TwoPhaseEngine
