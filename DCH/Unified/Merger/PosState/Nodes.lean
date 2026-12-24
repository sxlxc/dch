module

public import DCH.Unified.Merger.DirectLinks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

open PerturbCmp PerturbBridge PhysMergerImpl PointerBridgeSearch

variable {I : Inputs} {h g : Rows 10} {xs ys : List Site} {b : Bool}

/-- The two padding pairs do not represent source occurrences. -/
theorem lane_nodes (l : Lane h I b xs) :
    (xs.map Site.node).Nodup ∧ ∀ a ∈ xs, ∃ r, h.lookup a.node = some r ∧
      r 2 = .scalar (Seed.label b).code ∧ r 7 = .nil ∧ r 8 = .nil ∧ r 9 = .nil := by
  obtain ⟨f,i,j,k,m,sub,pair⟩ := l.search
  have nd := pair.nd
  simp only [List.nodup_cons,List.nodup_append] at nd
  refine ⟨nd.1.2.2,?_⟩
  intro a ha
  obtain ⟨n,hn,eq⟩ := List.getElem_of_mem ha
  obtain ⟨jump,st⟩ := pair.stored
  have pts := l.points
  have src : ∃ x y z w, MergerInit.source I b =
      x :: y :: (xs.map fun c => TaggedPoint.mk c.point (Seed.label b)) ++ [z,w] := by
    have e := congrArg (List.map fun p => TaggedPoint.mk p (Seed.label b)) pts
    cases b <;> simp [MergerInit.source,west,east,wrap,Inputs.side,Seed.label] at e ⊢
    all_goals simp [← e,Function.comp_def]
  obtain ⟨x,y,z,w,src⟩ := src
  have bound : n+2 < (Search.model (MergerInit.source I b)).length := by
    simp [Search.model,src]; omega
  have rd := sub _ _ (st.nodeRow (n+2) bound)
  have ad : Search.atAddr (i::j::xs.map Site.node ++ [k,m]) (n+2) = a.node := by
    simp [Search.atAddr,List.getElem?_append_left,hn,eq]
  rw [ad] at rd
  refine ⟨_,rd,?_,rfl,rfl,rfl⟩
  change Word.scalar ((Search.node (MergerInit.source I b) (n+2)).tag.code : ℝ) = _
  simp [src,Search.node,List.getElem?_append_left,hn]

theorem separate_nodes (l : Lane h I false xs) (r : Lane h I true ys) :
    ((xs ++ ys).map Site.node).Nodup := by
  rw [List.map_append,List.nodup_append]
  refine ⟨(lane_nodes l).1,(lane_nodes r).1,?_⟩
  intro i hi j hj e
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hi
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp hj
  obtain ⟨u,lu,tu,_⟩ := (lane_nodes l).2 a ma
  obtain ⟨v,lv,tv,_⟩ := (lane_nodes r).2 b mb
  rw [e,lv] at lu
  obtain rfl := Option.some.inj lu
  rw [tu] at tv
  norm_num [Seed.label,Tag.code] at tv

/-- The legacy layout requires all ten fields, including three literal nil words. -/
theorem stored_spares {a C j} (p : PtrChainStored h a C j) {i : ℕ} (hi : i < C.length)
    {r} (lk : h.lookup (a i) = some r) : r 7 = .nil ∧ r 8 = .nil ∧ r 9 = .nil := by
  obtain rfl := Option.some.inj (lk.symm.trans (p.nodeRow i hi))
  exact ⟨rfl,rfl,rfl⟩

end DCH.Unified.Merger.PosState
