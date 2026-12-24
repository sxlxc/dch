module

public import DCH.Hull.ChartSlotSchedule
import Mathlib.Tactic

/-! Deletion does not retire a block, even when the block becomes
empty. The actual deletion address determines an issued slot and
all other block handles remain unchanged. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
open PointerMachine HeapFrame Kinetic Tournament Parametric Outer Catalog
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j h : ℕ} {m k : Rows 6} {ids : List ℕ} {d : Table (epochHeight j)}
  {stack count : Word}

theorem head_erase (a : Head rep h) (own : a.Owned) (i : Address) (z : Deletion rep h)
    (raw : (a.erase hs own i).ret=some z) :
    z.head.ranks=a.ranks ∧ z.head.free=a.free ∧
    ∀ r,r≠z.slot → z.head.blocks.get r=a.blocks.get r := by
  unfold Head.erase at raw
  split at raw
  · contradiction
  · split at raw
    · obtain rfl := Option.some.inj raw
      refine ⟨rfl,rfl,?_⟩
      intro r ne
      exact (Cache.get_put ..).trans (ite_eq_right ne)
    · contradiction

def target (a : Tagged hs hp j) (p : Point) (live : p∈a.data.live) :
    Route (epochHeight j) :=
  (checkedRun (a.data.hit p) (a.data.LiveHit p) (a.data.actual_hit p live)).ret.1.2.slot

theorem target_active (a : Tagged hs hp j) (p : Point) (live : p∈a.data.live) :
    target a p live∈a.data.frame.epoch.head.ranks.flatten := by
  let found := checkedRun (a.data.hit p) (a.data.LiveHit p) (a.data.actual_hit p live)
  let i := found.ret.1.1
  let c := found.ret.1.2
  let f := a.data.frame
  have mem : c.line∈(f.epoch.head.blocks.get c.slot).lines :=
    (f.epoch.valid.2.2.points _ _).2 ⟨i,c,found.ret.2.1,rfl,found.ret.2.2.1,rfl⟩
  by_contra miss
  have vacant := f.epoch.valid.1.unused _ miss
  have empty : (f.epoch.head.blocks.get c.slot).lines=∅ := by
    change (BlockState.primary hs).lines (f.epoch.shadow.layer.blocks.get (target a p live))=∅
    rw [vacant,(BlockState.primary hs).empty_set]
  exact Finset.notMem_empty _ (empty ▸ mem)

theorem erase_order (a : Tagged hs hp j) (p : Point) (big live) :
    let f := a.data.frame.epoch.head
    let b := (a.erase p big live).ret.data.frame.epoch.head
    b.ranks=f.ranks ∧ b.free=f.free ∧
    ∀ r,r≠target a p live → b.blocks.get r=f.blocks.get r := by
  let found := checkedRun (a.data.hit p) (a.data.LiveHit p) (a.data.actual_hit p live)
  let i := found.ret.1.1
  let c := found.ret.1.2
  let f := a.data.frame
  let z := f.erase i c found.ret.2.1 found.ret.2.2.1 big Rebuild.logBudget_mono
  obtain ⟨raw,ident,_⟩ := remove_origin hs f.store (rankBudget j) f.epoch.valid.2.2
    i z.data z.returned
  have eq : z.data.primary.head=z.after.epoch.head := ident.trans (congrArg Catalog.Store.head z.updated)
  have order := head_erase f.epoch.head f.epoch.valid.2.2 i z.data.primary raw
  rw [eq,z.slot] at order
  exact order

variable {a : Tagged hs hp j}

theorem Schedule.erase (sched : Schedule a d ids m stack count)
    (p : Point) (big live) :
    Schedule (a.erase p big live).ret d ids m stack count := by
  obtain ⟨ranks,free,_⟩ := erase_order a p big live
  refine ⟨?_,?_,sched.separated⟩
  · rw [free];exact sched.pool
  · rw [ranks,free];exact sched.rank

theorem Schedule.erase_stable (sched : Schedule a d ids m stack count)
    (p : Point) (big live) (same : Stable d ids m k) :
    Schedule (a.erase p big live).ret d ids k stack count :=
  (sched.erase p big live).stable same

theorem Schedule.target_known (sched : Schedule a d ids m stack count)
    (p : Point) (live : p∈a.data.live) : d.Known (target a p live) :=
  sched.rank.names _ (target_active a p live)

theorem Gate.Entry.erase {s : Gate.Wide} (entry : Gate.Entry a d ids s m)
    (p : Point) (big live) : Gate.Entry (a.erase p big live).ret d ids s m :=
  (entry.schedule.erase p big live).entry entry.root entry.level entry.release

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
