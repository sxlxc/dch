module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Search

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row Split Mem)
open GuardWindow GuardWindowBridge Schedule
open scoped Classical

/-- A Stage 3 queue can use either its original search arena or a refreshed
arena. This transfer keeps the saved anchors and queue registers. -/
def queueInput_transfer {s : Mem} {xs : List Event} {old phy saved f phy' : Heap}
    (a : QueueInput s xs old phy) (eq : saved = a.saved)
    (stream : LocalSearch.Stream f phy' a.pool a.entries xs)
    (part : Split (saved ∪ f) saved f)
    (sub : CertRefine.Seed.Contains phy' f)
    (present : ∀ i ∈ dividers xs, i ∈ f) :
    QueueInput ⟨s.reg,saved ∪ f⟩ xs f phy' := by
  subst saved
  exact ⟨⟨a.saved,a.entries,a.pool,part,a.tape,a.keys,a.unique,a.cap,stream,
    a.single,sub,a.start,a.nil⟩,a.distinct,a.separate,present⟩

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
