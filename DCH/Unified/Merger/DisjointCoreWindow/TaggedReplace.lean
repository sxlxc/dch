module
public import DCH.Unified.Merger.DisjointCoreWindow.TaggedSides
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

namespace TaggedLane

variable {h g : Heap} {patch pre post : List Loc} {a b p : Loc} {j : PointerBridgeSearch.Links}

theorem old_prefix
    (chain : Tagged h ((pre ++ [a]) ++ p :: b :: post) j)
    (free : FreeOf h ((pre ++ [a]) ++ p :: b :: post) p)
    (edit : Existing h g a b patch ((pre ++ [a]) ++ b :: post)) :
    Segment g [] (pre ++ [a]) (patch ++ b :: post) := by
  intro l v r eq
  have mv : v ∈ pre ++ [a] := by rw [eq];simp
  have nd := chain.nd
  have ne := distinct_sides nd mv (a:=b) (by simp)
  rw [List.map_append] at nd
  have simple := (List.nodup_append.mp nd).1
  rw [eq] at simple
  have split : (pre ++ [a]) ++ p :: b :: post = l ++ v :: (r ++ p :: b :: post) := by
    rw [eq,List.append_assoc,List.cons_append]
  obtain ⟨u,w,lu,rw_,rd⟩ := read chain split
  have off : w ≠ .ptr p.node := (free v (List.mem_append_left _ mv) _ rd).2
  have new := edit _ (List.mem_append_left _ mv) _ _ _ _ rd
  rw [ite_eq_right ne,last_test simple eq] at new
  have toRight := rw_.replace off patch
  rw [List.append_assoc] at toRight
  exact ⟨u,w,lu,toRight,new⟩

theorem old_suffix
    (chain : Tagged h ((pre ++ [a]) ++ p :: b :: post) j)
    (free : FreeOf h ((pre ++ [a]) ++ p :: b :: post) p)
    (edit : Existing h g a b patch ((pre ++ [a]) ++ b :: post)) :
    Segment g ((pre ++ [a]) ++ patch) (b::post) [] := by
  intro l v r eq
  have mv : v ∈ b :: post := by rw [eq];simp
  have nd := chain.nd
  have ne := (distinct_sides nd (v:=a) (by simp) (List.mem_cons_of_mem p mv)).symm
  rw [List.map_append] at nd
  have simple := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).2
  rw [eq] at simple
  have split : (pre ++ [a]) ++ p :: b :: post = ((pre ++ [a]) ++ p :: l) ++ v :: r := by
    rw [eq,List.append_assoc (pre ++ [a]),List.cons_append]
  obtain ⟨u,w,lu,rw_,rd⟩ := read chain split
  have off : u ≠ .ptr p.node := (free v (List.mem_append_right _ (.tail p mv)) _ rd).1
  have new := edit _ (List.mem_append_right _ mv) _ _ _ _ rd
  rw [ite_eq_right ne,first_test simple eq] at new
  rw [List.append_nil]
  exact ⟨u,w,lu.replace off patch,rw_,new⟩

theorem replace (chain : Tagged h ((pre ++ [a]) ++ p :: b :: post) j)
    (free : FreeOf h ((pre ++ [a]) ++ p :: b :: post) p)
    (edit : Existing h g a b patch ((pre ++ [a]) ++ b :: post))
    (middle : Segment g (pre ++ [a]) patch (b::post))
    (nd : (((pre ++ [a]) ++ patch ++ b :: post).map Loc.node).Nodup) :
    ∃ jump, Tagged g ((pre ++ [a]) ++ patch ++ b :: post) jump := by
  apply Segment.tagged _ nd
  apply Segment.append
  · rw [List.append_nil]
    exact Segment.append (old_prefix chain free edit) middle
  rw [List.nil_append]
  exact old_suffix chain free edit

end TaggedLane

end DCH.Unified.Merger.DisjointCoreWindow
