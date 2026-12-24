module
public import DCH.Unified.Merger.SpineFront.ReducedLane
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open TaggedLane Crossing
variable {mask : Masked} {h g k : Heap} {patch pre post : List Loc} {a b p : Loc} {j : PointerBridgeSearch.Links}

theorem reduced_prefix
    (chain : Tagged h ((pre ++ [a]) ++ p :: b :: post) j)
    (free : NoJump mask h ((pre ++ [a]) ++ p :: b :: post) p)
    (reduce : Reduced mask k g ((pre ++ [a]) ++ b :: post))
    (edit : Existing h k a b patch ((pre ++ [a]) ++ b :: post)) :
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
  have away := distinct_sides chain.nd mv (a:=p) List.mem_cons_self
  have off := (free v (List.mem_append_left _ mv) away _ rd).2
  change thin mask v 6 w ≠ _ at off
  have new := edit _ (List.mem_append_left _ mv) _ _ _ _ rd
  rw [ite_eq_right ne,last_test simple eq] at new
  have toRight := (thin_points rw_ mask v 6).replace off patch
  rw [List.append_assoc] at toRight
  exact ⟨_,_,thin_points lu _ _ _,toRight,reduce v (List.mem_append_left _ mv) _ _ _ _ new⟩

theorem reduced_suffix
    (chain : Tagged h ((pre ++ [a]) ++ p :: b :: post) j)
    (free : NoJump mask h ((pre ++ [a]) ++ p :: b :: post) p)
    (reduce : Reduced mask k g ((pre ++ [a]) ++ b :: post))
    (edit : Existing h k a b patch ((pre ++ [a]) ++ b :: post)) :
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
  have diff : v.node ≠ p.node := by
    have sym := List.nodup_cons.mp (List.nodup_append.mp (show
      ((pre ++ [a]).map Loc.node ++ p.node :: (b::post).map Loc.node).Nodup from nd)).2.1
    exact fun e => sym.1 (e ▸ List.mem_map_of_mem mv)
  have off := (free v (List.mem_append_right _ (.tail p mv)) diff _ rd).1
  change thin mask v 5 u ≠ _ at off
  have new := edit _ (List.mem_append_right _ mv) _ _ _ _ rd
  rw [ite_eq_right ne,first_test simple eq] at new
  rw [List.append_nil]
  exact ⟨_,_,(thin_points lu mask v 5).replace off patch,thin_points rw_ _ _ _,
    reduce v (List.mem_append_right _ mv) _ _ _ _ new⟩

end DCH.Unified.Merger.SpineFront
