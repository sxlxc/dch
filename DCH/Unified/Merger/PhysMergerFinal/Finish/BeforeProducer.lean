module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Observer
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeWire
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FusePricing
import Mathlib.Tactic

/-! Before the gap scan, an edit producer starts with the classified queue and stops at the input
to the wire pass. The suffix discharges the remaining return obligations,
including the two argument registers and persistence of the invariant. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Before
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The producer can use any fixed number of private registers beyond
the two shared banks. Its work may use the fee certificate of the join. -/
structure ProducerWith (P : Invariant) where
  action : Bool → Bool → Repair.Suite
  reserve : ℕ
  save : Fin 3 ↪ Fin (Finish.extra reserve)
  observer : Observer P save
  C : ℕ
  code : Bool → Bool → Code reserve
  runs : ∀ {D root I K u k h J G side p xs flip f} {s mid : Start.CursorMem},
    PerturbedEdit I K side p xs J G flip →
    Split s.heap h f →
    s.reg (Start.cursorArg 0) = .ptr (u p) →
    s.reg (Start.cursorArg 9) = .ptr root →
    DirStored10 D f (I.points ∪ xs.toFinset) →
    Supplied D f (s.reg (Start.cursorArg 1)) flip xs →
    (Start.prepare flip side).Runs s mid (Start.fullRate*(1+xs.length))
      (Start.space*(volume I + xs.length) + f.keys.card) →
    ∀ {out} (job : Start.Work root I J K G u side flip p xs h f s.base out),
    Start.Built job → (P.holds job.x I K ∧ AtView D root I K u k h job.x p) → Nonempty (Start.Enclosed job mid) →
    ∀ y : Start.Probe.TableMem, y.base.base.base = Start.record mid job.a.pivot →
    Start.Probe.Reading job y →
    ∀ scratch : Fin (Finish.extra reserve) → Word, Remembered h (u p) root (scratch ∘ save) →
    observer.saved job scratch →
    ∃ t n, (code flip side).Runs (y.extend scratch) t n
      (C * (volume I + xs.length) + f.keys.card) ∧
      WireInput P D (P.pricing.balance I K job.x) C n job (bank t) (action flip side)

abbrev Producer (α β : ℕ) := ProducerWith (Traversal.indexed α β)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Before
