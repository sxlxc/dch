module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Service
import Mathlib.Tactic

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
namespace IndexedHull
open Hull (Field)
variable {x y : Data} {j : Bypasses} {h g : Heap}
  {J : Inputs} {H : Finset Point} {u : Name}
  {z : Hull.Window} {v : TieBookWrapper.Data} {ps : List Point}
  {root : ℕ} {tab : IncidentTable} {core : Heap} {w : SpineBack.Window}

theorem prepared_reads (a : Repair.Prepared y tab w J H root g (z.heap v ps core)) :
    ReadsAt y g core := a.prior.at_commit

theorem prepared_path (graph : Graph y root h) (placement : Placement h g y.all.toFinset tab)
    (logic : BareLogical y J H u) (slots : ∀ v ∈ y.all, OwnerSlots y v (tab v))
    (iv : Interval z v ps y) (same : ∀ b, nodes y b = nodes x b)
    (a : Repair.Prepared y tab w J H root g (z.heap v ps core)) (tracks : Tracks x j core) :
    Path x core z.pre z.post (z.edges v ps) :=
  Commit.route_before ⟨graph,placement,slots,same,prepared_reads a,tracks⟩ logic iv

end IndexedHull

end DCH.Unified.Merger.PhysMergerFinal.Finish
