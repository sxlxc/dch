module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Rate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Cost
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront
open TieBookWrapper (Heap Row Mem Split)
open MergerBands GuardWindow GuardWindowBridge Schedule Queue
open FingerTree24Mut (Step)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open DisjointCoreWindow SpineCore SpineFront PerturbCmp Filter
open TieBookWrapper (Name)
open TaggedLane PointerBridgeSearch TaggedBridgeSearch
open Start.Bridge (side hull_of_side union_sides)
open Set

variable {x y : Data} {h g base : Heap} {root : ℕ} {I J A B : Inputs} {K G : Finset Point}
  {u : Name} {w : Words} {a : Anchors} {lo hi v : Loc} {b flip d dir : Bool}
  {pkt : List Point} {vs : List Loc} {p : Point} {o : OwnerRec} {τ : Params} {j : Fin 6}

open DCH.Merger.Physical.BridgeCode BypassTable Overlay CutList
variable {e : Point × Point} {view : SpliceView}


variable {fresh : List Point}

open MergerReplace.Search (atAddr model)
variable {L : List Loc} {tag : ℕ → Word} {links : Links} {phy : Heap}

open MergerCharges DCH.Merger.Physical
variable {ans : SearchResult} {e' : ExecutedSearch}

open SymbolicBridgeSearch (symBridgeLoop)
variable {item : Event} {pool : Finset Point} {grid : Heap}

theorem Recorded.seen (rec_ : Recorded w x lo a.pivot hi)
    (lay : HistoricalLayout x root I K u base)
    (mod : Forecast x y I J K G b flip a lo hi pkt vs)
    (edit : PerturbedEdit I K b p pkt J G flip)
    (nd : (y.all.map Loc.node).Nodup)
    (tagged : ∀ d, Tagged h (y.lane d) (y.jump d)) (nil : ∀ d i dir, y.jump d i dir = none)
    (put : (patch false).Runs ⟨w,h⟩ ⟨w,g⟩ 950 h.keys.card) :
    Seen x y lo a.pivot hi g := by
  obtain ⟨t,run,go⟩ := patch_runs false (rec_.readable lay mod tagged nil)
  have eq : t = g := by
    obtain ⟨_,eq,one,_⟩ := run.call
    obtain ⟨_,other,two,_⟩ := put.call
    exact congrArg Store.heap (eq.symm.trans ((congrArg (patch false).memory (one.unique two).1).trans other))
  subst t
  exact go.seen rec_ lay mod edit nd tagged nil

theorem Seen.extend (seen : Seen x y lo v hi g) (inc : CertRefine.Seed.Contains g phy) :
    Seen x y lo v hi phy := by
  intro d z m
  obtain ⟨r,lk,ok⟩ := seen d z m
  exact ⟨r,inc _ _ lk,ok⟩


end DCH.Unified.Merger.PhysMergerFinal.Cost
