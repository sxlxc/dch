module
public import DCH.Unified.Merger.DisjointCoreCreate.EventBound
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

open MergerInit SymbolicCreate Bridge
namespace Anchors

def Source (xs : List Loc) (z : SymX) := ∃ p ∈ xs, z = .point p.point

theorem origin (l r : Ray.Slider) (prev : Option TaggedPoint) (c : Ray.Slider) (xs : List TaggedPoint) :
    ∀ m ∈ Ray.trace l r (Ray.origins prev c xs), ∃ p ∈ xs, m.origin = .point p := by
  induction xs generalizing prev l r c with
  | nil => simp [Ray.origins,Ray.trace]
  | cons p xs ih =>
    intro m mem
    simp only [Ray.origins] at mem
    split at mem
    · rw [Ray.trace,List.mem_cons] at mem
      rcases mem with rfl|h
      · exact ⟨p,List.mem_cons_self,rfl⟩
      obtain ⟨q,n,e⟩ := ih _ _ _ _ _ h
      exact ⟨_,.tail _ n,e⟩
    obtain ⟨q,n,e⟩ := ih _ _ _ _ _ mem
    exact ⟨_,.tail _ n,e⟩

variable {I : Inputs} {x : Data} {d : Bool}

def Sources (I : Inputs) (x : Data) := ∀ d, (x.lane d).map Loc.point = MergerInit.source I d

theorem sources (s : ∀ d, (x.lane d).map Loc.point = source I ∅ d) : Sources I x := by
  intro d;rw [s];cases d
  · exact (initial_sources I).1.symm
  exact (initial_sources I).2.symm

theorem vertices (src : Sources I x) :
    ∀ m ∈ greedy none (Ray.stream I d), Source (x.lane d) m.origin := by
  intro m mem
  have h := (greedy_sub none (Ray.stream I d)).subset mem
  unfold Ray.stream Ray.markers at h
  obtain ⟨q,n,e⟩ := origin _ _ _ _ _ m h
  change q ∈ MergerInit.source I d at n
  rw [← src] at n
  obtain ⟨v,k,rfl⟩ := List.mem_map.mp n
  exact ⟨_,k,e⟩

theorem windows_cross (src : Sources I x) :
    ∀ g ∈ windows (events I d), Cross (x.lane d) (x.lane (!d)) g.lo ∧
      Cross (x.lane d) (x.lane (!d)) g.hi := by
  have on_ (e : Event) (m : e ∈ events I d) : Cross (x.lane d) (x.lane (!d)) e.1 := by
    apply from_events;rw [src,src];exact m
  intro g m
  obtain ⟨⟨a,b⟩,n,rfl⟩ := List.mem_map.mp m
  obtain ⟨xs,ys,eq⟩ := Overlay.neighbors_split (List.mem_filter.mp n).1
  change events I d = _ at eq
  exact ⟨on_ _ (by rw [eq];simp),on_ _ (by rw [eq];simp)⟩

end Anchors
end DCH.Unified.Merger.DisjointCoreCreate
