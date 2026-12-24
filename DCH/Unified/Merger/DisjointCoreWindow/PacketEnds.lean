module
public import DCH.Unified.Merger.DisjointCoreWindow.LinkWrites
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

namespace TaggedLane
open InitLane (Wide)

variable {h g : Heap} {vs l r : List Loc} {v a b : Loc} {e : Endpoints}
  {t : Wide} {p q : Word}

theorem first_last (front_ : front (vs.map Loc.node) = .ptr e.firstNode)
    (back_ : front (vs.map Loc.node).reverse = .ptr e.lastNode) :
    after vs = .ptr e.firstNode ∧ before vs = .ptr e.lastNode := by
  rw [front,List.head?_map] at front_
  rw [front,List.head?_reverse,List.getLast?_map] at back_
  exact ⟨front_,back_⟩

theorem after_join (nd : ((l ++ v::r).map Loc.node).Nodup)
    (first : after (l ++ v::r) = .ptr e.firstNode) (u : List Loc) :
    (if v.node = e.firstNode then before u else before l) = before (u ++ l) := by
  cases l with
  | nil =>
    have eq := Word.ptr.inj first
    rw [ite_eq_left eq,List.append_nil]
  | cons a l =>
    have ne := (List.nodup_cons.mp nd).1
    have diff : v.node ≠ e.firstNode := by
      rw [← show a.node = e.firstNode from Word.ptr.inj first]
      exact fun eq => ne (eq ▸ List.mem_map_of_mem (by simp : v ∈ l ++ v::r))
    rw [ite_eq_right diff,before,before,List.getLast?_append_of_ne_nil _ (by simp)]

theorem before_join (nd : ((l ++ v::r).map Loc.node).Nodup)
    (last : before (l ++ v::r) = .ptr e.lastNode) (u : List Loc) :
    (if v.node = e.lastNode then after u else after r) = after (r ++ u) := by
  cases r using List.reverseRecOn with
  | nil =>
    have eq : v.node = e.lastNode := by simpa [before,optPtr] using last
    rw [ite_eq_left eq,List.nil_append]
  | append_singleton r z =>
    have pos : z.node = e.lastNode := by
      rw [← List.cons_append,← List.append_assoc] at last
      rw [before,List.getLast?_concat] at last
      exact Word.ptr.inj last
    rw [List.map_append,List.nodup_append] at nd
    have ne := (List.nodup_cons.mp nd.2.1).1
    have diff : v.node ≠ e.lastNode := by
      rw [← pos]
      exact fun eq => ne (eq.symm ▸ List.mem_map_of_mem (by simp : z ∈ r ++ [z]))
    rw [ite_eq_right diff];cases r <;> rfl

theorem end_members (start : front (vs.map Loc.addr) = .ptr e.firstLoc)
    (stop : front (vs.map Loc.addr).reverse = .ptr e.lastLoc)
    (first : front (vs.map Loc.node) = .ptr e.firstNode)
    (last : front (vs.map Loc.node).reverse = .ptr e.lastNode) :
    (∃ v ∈ vs, e.start = pins v) ∧ (∃ v ∈ vs, e.stop = pins v) := by
  rw [front,List.head?_map] at start first
  rw [front,List.head?_reverse,List.getLast?_map] at stop last
  constructor
  · cases eq : vs.head? with
    | none => simp [eq,optPtr] at start
    | some v =>
      rw [eq] at start first
      exact ⟨v,List.mem_of_head? eq,by rw [Endpoints.start,← Word.ptr.inj start,← Word.ptr.inj first];rfl⟩
  cases eq : vs.getLast? with
  | none => simp [eq,optPtr] at stop
  | some v =>
    rw [eq] at stop last
    exact ⟨v,List.mem_of_getLast? eq,by rw [Endpoints.stop,← Word.ptr.inj stop,← Word.ptr.inj last];rfl⟩

end TaggedLane

end DCH.Unified.Merger.DisjointCoreWindow
