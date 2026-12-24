module
public import DCH.Unified.Merger.DisjointCoreWindow.TaggedLayout
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

namespace TaggedLane
open PointerBridgeSearch
open MergerReplace.Search (atAddr model)

variable {h g : Heap} {xs ys zs l r : List Loc} {v : Loc} {j : Links}

theorem Segment.append (left : Segment h l xs (ys ++ r)) (right : Segment h (l ++ xs) ys r) :
    Segment h l (xs ++ ys) r := by
  intro p u q e
  rcases List.append_eq_append_iff.mp e with ⟨w,eq,more⟩|⟨w,eq,more⟩
  · subst p
    rw [← List.append_assoc]
    exact right _ _ _ more
  cases w with
  | nil =>
    simp only [List.append_nil,List.nil_append] at eq more
    subst xs
    simpa using right [] u q more.symm
  | cons a w =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj more
    change Cell h _ _ ((w ++ ys) ++ r)
    rw [List.append_assoc]
    exact left p u w eq

theorem Segment.single (m : Cell h l v r) : Segment h l [v] r := by
  rintro (_|⟨p,ps⟩) u q e
  · obtain ⟨rfl,rfl⟩ := List.cons.inj e
    simpa using m
  have len := congrArg List.length e
  simp at len

theorem Segment.tagged (path : Segment h [] xs []) (nd : (xs.map Loc.node).Nodup) :
    ∃ jump, Tagged h xs jump := by
  apply assemble nd
  intro l v r e
  simpa using path l v r e

theorem Tagged.nd (chain : Tagged h xs j) : (xs.map Loc.node).Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i k eq
  apply Fin.ext
  have len : (model (xs.map Loc.point)).length = (xs.map Loc.node).length := by simp [model]
  apply chain.injective _ (len.symm ▸ i.isLt) _ (len.symm ▸ k.isLt)
  simp only [atAddr,List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem k.isLt,
    Option.getD_some]
  exact eq

theorem Tagged.move (chain : Tagged h xs j)
    (same : ∀ v ∈ xs, g.lookup v.node = h.lookup v.node) : Tagged g xs j := by
  refine ⟨chain.toLayout,?_⟩
  intro i hi
  have lt : i < xs.length := by simpa [TaggedBridgeSearch.SymChain.length,model] using hi
  exact (show g.lookup (atAddr (xs.map Loc.node) i) = _ from by
    rw [at_node lt];exact same _ (List.getElem_mem lt)).trans (chain.nodeRow i hi)

theorem pointsTo.map {w : Word} (m : pointsTo xs w) (f : Loc → Loc)
    (eq : ∀ v, (f v).node = v.node) : pointsTo (xs.map f) w := by
  rcases m with rfl|⟨u,mu,rfl⟩
  · exact .inl rfl
  exact .inr ⟨_,List.mem_map_of_mem mu,by rw [eq]⟩

theorem map_lane (chain : Tagged h xs j) (f : Loc → Loc)
    (node : ∀ v, (f v).node = v.node)
    (change : ∀ v ∈ xs, ∀ p q a b, h.lookup v.node = some (searchRow v p q a b) →
      g.lookup v.node = some (searchRow (f v) p q a b)) : ∃ jump, Tagged g (xs.map f) jump := by
  have eq : Loc.node ∘ f = Loc.node := funext node
  apply assemble (by rw [List.map_map,eq];exact chain.nd)
  intro p u q e
  obtain ⟨l,z,eq₁,rfl,rem⟩ := List.map_eq_append_iff.mp e
  obtain ⟨v,r,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp rem
  obtain ⟨a,b,lhs,rhs,rd⟩ := read chain eq₁
  refine ⟨a,b,lhs.map f node,rhs.map f node,?_⟩
  rw [node,before,after,List.getLast?_map,List.head?_map,Option.map_map,Option.map_map,eq]
  exact change v (by simp [eq₁]) _ _ _ _ rd

end TaggedLane

end DCH.Unified.Merger.DisjointCoreWindow
