module
public import DCH.Unified.Merger.DisjointCoreCreate.MarkBank
public import DCH.Unified.Merger.DisjointCoreCreate.Extract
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

open SymbolicCreate (HeapSub)
open TaggedBridgeSearch
open MergerReplace.Search (atAddr model)
namespace Reown

variable {x : Data} {b : Bool} {h g : Heap}

theorem loc (a : Lane x h b) (sub : HeapSub g h) (inv_ : Inventory g (inv (x.lane b))) :
    locators.owns (first (x.lane b)) g := by
  apply walk_owns _ sub inv_.keys inv_.simple
  have path := Mark.path_of (Cuts.path_from (xs:=[]) a rfl)
  change Mark.path h (x.lane b) at path
  have cache (v : Loc) (m : v ∈ x.lane b) : h.lookup v.cache = some (cacheRow v) := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
    exact (a.cells i hi).2.2.1
  generalize x.lane b = vs at path cache ⊢
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    exact ⟨path.1,cache _ List.mem_cons_self,ih path.2 (fun _ m => cache _ (.tail _ m))⟩

theorem node (a : Lane x h b) (sub : HeapSub g h)
    (inv_ : Inventory g ((x.lane b).map Loc.node)) :
    search.owns (front ((x.lane b).map Loc.node)) g := by
  let vs := x.lane b
  refine ⟨atAddr (vs.map Loc.node),(fun i => .ptr (atAddr (ids vs) i)),
    ⟨model (vs.map Loc.point),x.jump b⟩,⟨a.tagged.toLayout,?_⟩,?_,?_⟩
  · intro i hi
    exact inv_.read sub (node_mem vs hi Loc.node) (a.tagged.nodeRow i hi)
  · rw [inv_.keys,SymChain.length,model,show (vs.map Loc.point).length =
      (vs.map Loc.node).length by simp,chainKeys_list]
  rw [SymChain.length,model,show (vs.map Loc.point).length =
    (vs.map Loc.node).length by simp]
  change front (vs.map Loc.node) = _
  cases vs <;> rfl

theorem cut (a : Lane x h b) (sub : HeapSub g h)
    (inv_ : Inventory g ((x.cuts b).flatMap Cut.ids)) :
    shortcuts.owns (front ((x.cuts b).map Cut.addr)) g := by
  have l : Cuts.linked h (x.cuts b) := by
    apply Cuts.build_links (w:=Mark.frontCut (x.cuts b))
    · have tr := Mark.track_from (xs:=[]) a rfl
      change Mark.track h (x.cuts b) at tr
      generalize x.cuts b = cs at tr ⊢
      induction cs with
      | nil => rfl
      | cons c cs ih =>
        obtain ⟨⟨_,lk,_,_,e⟩,tail⟩ := tr
        exact ⟨rfl,_,lk,by rw [e];exact ih tail⟩
    intro xs c ys e
    have len : xs.length < (x.cuts b).length := by simp [e]
    have row := (a.cut _ len).2.2
    rw [show (x.cuts b)[xs.length] = c by simp [e],prev,e,← List.map_take,List.take_left] at row
    exact ⟨_,row⟩
  apply l.owns 31 _ sub inv_
  intro c m
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  exact ⟨(a.cut _ hi).1,(a.cut _ hi).2.1⟩

end Reown
end DCH.Unified.Merger.DisjointCoreCreate
