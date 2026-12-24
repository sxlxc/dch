module
public import DCH.Unified.Merger.DisjointCoreCreate.AnchorSlice
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open MergerInit SymbolicCreate Archive Bridge Overlay Filter
namespace Anchors

variable {I : Inputs} {x : Data} {t : Params}

theorem marker_order {ms : List Marker} {vs : List Selected}
    (r : List.Forall₂ (Agrees I.points t) ms vs)
    (ord : vs.Pairwise (fun p q => p.origin.1 < q.origin.1)) :
    ms.Pairwise (fun p q => p.origin.evalX t < q.origin.evalX t) ∧
    ∀ m ∈ ms, Eligible I.points t m.origin := by
  have eq : ms.map (fun m => m.origin.evalX t) = vs.map (fun v => v.origin.1) := by
    clear ord
    induction r with
    | nil => rfl
    | cons a _ ih => rw [List.map_cons,List.map_cons,a.atOrigin,ih]
  have pair : (vs.map (fun v => v.origin.1)).Pairwise (· < ·) := List.pairwise_map.mpr ord
  rw [← eq,List.pairwise_map] at pair
  refine ⟨pair,?_⟩
  clear eq ord pair
  induction r with
  | nil => simp
  | cons a _ ih =>
    intro m h
    rcases List.mem_cons.mp h with rfl|n
    · exact a.origin
    exact ih _ n

theorem placed (legal : I.Legal) (src : Sources I x)
    (proj : ∀ᶠ t in levels, Projection x I (painted t I ∅) t) (b : Bool) :
    ∀ᶠ p in levels, Placed (x.lane b) (x.lane (!b)) p (cells I b) := by
  filter_upwards [events_correct legal b,Ray.stream_correct legal b,accurate I.points,
    TieBookWrapper.initial I,TieBookWrapper.padded legal ∅,proj] with p gate cand cmp eq pad pr
  change painted p I ∅ = evaluated p I at eq
  change TieBookWrapper.Padded I (painted p I ∅) at pad
  rw [eq] at pad pr
  let J := evaluated p I
  have good : (Inputs.mk (J.side b) (J.side (!b))).Legal := by
    cases b
    · exact pad.legal
    exact ⟨pad.legal.2,pad.legal.1⟩
  have gp : GeneralPosition ((J.side b).toFinset ∪ (J.side (!b)).toFinset : Finset Point) := by
    cases b
    · exact pad.general
    rw [Finset.union_comm];exact pad.general
  have sep : Disjoint (J.side b).toFinset (J.side (!b)).toFinset := by
    cases b
    · exact pad.apart
    exact pad.apart.symm
  have order : (realBands (J.side b) (J.side (!b))).Pairwise (fun a c => a.2 ≤ c.1) := by
    rw [show J.side b = UpperChain (J.side b).toFinset from good.1,
      show J.side (!b) = UpperChain (J.side (!b)).toFinset from good.2]
    exact realBands_order gp sep
  obtain ⟨V,_,rows,sorted,_⟩ := greedy_initial good cmp cand
  have align_ : MergerInit.Aligned I b p := ⟨gate,GateSpec.windows gate⟩
  obtain ⟨o,w⟩ := windows_order align_.2 order (by
    intro g m
    obtain ⟨a,b,_,lt,_,rfl⟩ := mem_realBands.mp m
    exact lt)
  obtain ⟨markers,ok⟩ := marker_order rows sorted
  exact (sliced pr cmp _ _ (windows_cross src) (fun m h => ⟨vertices src _ h,ok m h⟩)
    (safe_windows align_) o w markers).1

end Anchors
end DCH.Unified.Merger.DisjointCoreCreate
