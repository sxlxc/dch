module

public import DCH.Unified.Merger.PhysMergerImpl.Prefix
public import DCH.Unified.Merger.PhysMergerImpl.LocalSearch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical


open PointerBridgeSearch
open MergerInit (source source_pool)
open MergerReplace.Search (atAddr node model)
open SymbolicBridgeSearch

/-- One of the two stored lists after the paired splices. -/
structure Track (h : Rows 10) (I : Inputs) (side : Bool) where
  xs : List ℕ
  j : Links
  stored : PtrChainStored h (atAddr xs) (model (source I side)) j
  paired : Link.Reciprocal (source I side).length j

namespace Track
variable {h : Rows 10} {I : Inputs} {side : Bool} (a : Track h I side)

def interval (lo n : ℕ) (positive : 0 < n) (limit : lo+n ≤ (source I side).length)
    (links : Link.Internal a.j lo n) : Link.Interval h :=
  ⟨_,_,_,a.stored,lo,n,positive,limit,links⟩

theorem pool {lo n : ℕ} (pos : 0 < n) (bound : lo+n ≤ (source I side).length)
    (links : Link.Internal a.j lo n) :
    (a.interval lo n pos bound links).model.pointsIn I.points := by
  have point (i : ℕ) (hi : i < (source I side).length) :
      node (source I side) i ∈ activePool I.points := by
    apply source_pool I side
    simp [node,hi]
  intro i hi p hp
  change i < n at hi
  simp only [interval,Link.Interval.model,Link.segment,model,SymNeighbors.points,
    List.mem_append,List.mem_singleton] at hp
  rcases hp with (prev|rfl)|next
  · split at prev
    · contradiction
    simp only [Option.toList_some,List.mem_singleton] at prev
    exact prev.symm ▸ point _ (by omega)
  · exact point _ (by omega)
  by_cases last : i+1 = n
  · simp [last] at next
  simp [last] at next
  exact next.symm ▸ point _ (by omega)

end Track

variable {d : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {side : Bool} {p : Point} {L : List Point} {t : State} {owned frame : Rows 10}
local notation "J" => I.replace side p L

theorem Both.chains (post : Both d dir I loc phi side p L owned frame t) :
    ∃ (a : Track t.heap J side) (b : Track t.heap J (!side)),
      ∀ i < (source J side).length, ∀ k < (source J (!side)).length,
        atAddr a.xs i ≠ atAddr b.xs k := by
  obtain ⟨g,rest,xs,other,ys,_,_,dis,first,second,_,_,change⟩ := post
  have sub : Seed.Contains (other ∪ g) t.heap := by
    have out : ∃ v, t.heap = v ∪ ((other ∪ g) ∪ frame) ∧ v.Disjoint ((other ∪ g) ∪ frame) := by
      rcases change with ⟨_,_,_,_,_,_,_,_,_,res,_⟩ | ⟨_,_,_,_,_,_,res,_⟩
      · exact ⟨_,res.heap,res.sep⟩
      exact ⟨_,res.heap,res.sep⟩
    obtain ⟨v,eq,dv⟩ := out
    rw [eq]
    exact fun _ _ lk => under dv ((Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk)).trans lk)
  have eq : source I (!side) = source J (!side) := by cases side <;> rfl
  rw [eq] at second
  obtain ⟨a,ra,pa⟩ := first.arcs
  obtain ⟨b,rb,pb⟩ := second.arcs
  refine ⟨⟨xs,a,⟨ra.toLayout,fun i m => sub _ _ (under dis (ra.nodeRow i m))⟩,pa⟩,
    ⟨ys,b,⟨rb.toLayout,fun i m => sub _ _ ((Finmap.lookup_union_left
      (Finmap.mem_of_lookup_eq_some (rb.nodeRow i m))).trans (rb.nodeRow i m))⟩,pb⟩,?_⟩
  intro i hi k hk e
  change atAddr xs i = atAddr ys k at e
  exact dis _ (Finmap.mem_of_lookup_eq_some (rb.nodeRow k hk))
    (e ▸ Finmap.mem_of_lookup_eq_some (ra.nodeRow i hi))

end DCH.Unified.Merger.PhysMergerImpl
