module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SharedRead
import Mathlib.Tactic

/-! Rebuild the right renewal on a heap where the left root list head
has changed. Only retired and scratch rows require exact agreement. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate MergerBands SymbolicCreate
open TieBookWrapper (Heap Row Split)
open BackChain Retiring
open scoped Classical
namespace Shared
variable {h g f a b : Heap} {i : ℕ} {vs : List Loc} {p : Slab.Plan}

theorem Reads.renew (keep : Reads f g) (dis : a.Disjoint f) (apart : a.Disjoint g)
    (rd : Renew.Ready ⟨p.d,a ∪ f⟩ p.w f) : Renew.Ready ⟨p.d,a ∪ g⟩ p.w g := by
  obtain ⟨⟨scratch,hp,sep,len,blocks⟩,⟨gs,gr,gp⟩,⟨ms,mr,mp⟩,⟨vs,vr,vp⟩,⟨ds,dr,dp⟩⟩ := rd
  have eq := (Finmap.union_cancel dis sep).mp hp
  subst scratch
  exact ⟨⟨a,rfl,apart,len,blocks⟩,⟨gs,gr,keep.guards gp⟩,⟨ms,mr,keep.points mp⟩,
    ⟨vs,vr,keep.points vp⟩,⟨ds,dr,keep.gaps dp⟩⟩

def rest (h b a : Heap) := Arena.clearedRows h (b.keys ∪ a.keys).toList

theorem payload (foot : Slab.Footprint p h b a f)
    (keep : ∀ i ∈ f.keys, Fields h g i inspected) : Reads f (p.slice (rest g b a)) := by
  intro i r rd
  have live := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
  have eq : Fields (rest h b a) (rest g b a) i inspected := by
    intro q lk
    simp only [rest,Arena.clearedRows_lookup] at lk ⊢
    split at lk
    · contradiction
    rw [ite_eq_right ‹_›]
    exact keep _ live _ lk
  exact eq.update p.stop 1 .nil _ (foot.payloadSub _ _ rd)

theorem peel (foot : Slab.Footprint p h b a f)
    (exact_ : Agrees h g (b.keys ∪ a.keys)) :
    Split g b (a ∪ rest g b a) ∧ a.Disjoint (rest g b a) := by
  obtain ⟨base,part,dis⟩ := foot.partition
  have sub : HeapSub (b ∪ a) g := by
    intro i row rd
    have key := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
    rw [Finmap.keys_union] at key
    have one : Split h (b ∪ a) base := by
      exact ⟨part.eq.trans (Finmap.union_assoc ..).symm,
        rows_disjoint_union_left.mpr ⟨(rows_disjoint_union_right.mp part.sep).2,dis⟩⟩
    exact (exact_ i key).trans (one.read rd)
  have sep := split_of_sub sub
  rw [Finmap.keys_union] at sep
  obtain ⟨x,y⟩ := rows_disjoint_union_left.mp sep.sep
  exact ⟨⟨sep.eq.trans (Finmap.union_assoc ..),
    rows_disjoint_union_right.mpr ⟨(rows_disjoint_union_right.mp part.sep).1,x⟩⟩,y⟩

theorem preserve (foot : Slab.Footprint p h b a f)
    (scratch : Agrees h g (b.keys ∪ a.keys)) (keep : ∀ i ∈ f.keys, Fields h g i inspected) :
    Slab.Ready p g (p.slice (rest g b a)) := by
  obtain ⟨part,dis⟩ := peel foot scratch
  have look := payload foot keep
  have sep : a.Disjoint (p.slice (rest g b a)) :=
    (TieBookWrapper.sepKeys (updField_keys ..) (rows_disjoint_comm dis)).symm
  have stop : ∀ i, p.stop = some i → i ∈ rest g b a := by
    intro i e
    have m := look.live foot.last i e
    rwa [Slab.Plan.slice,updField_keys,Finmap.mem_keys] at m
  have slice : p.slice (a ∪ rest g b a) = a ∪ p.slice (rest g b a) := by
    unfold Slab.Plan.slice
    rw [rows_union_comm dis,updField_union_left _ _ (rows_disjoint_comm dis) stop]
    exact rows_union_comm (rows_disjoint_comm sep)
  obtain ⟨cs,old,inv,links,defs⟩ := foot.cuts
  refine ⟨⟨b,_,cs,part,old,inv,links,defs,?_⟩,
    ⟨look.path foot.source.lane,foot.source.simple,foot.source.caches,foot.source.order⟩,
    look.keys foot.root,look.live foot.pre,look.live foot.post,look.live foot.last,
    foot.pool,look.marks foot.source.lane foot.marks⟩
  rw [slice]
  exact look.renew (p:=p) foot.scratchSep sep foot.renew

end Shared
end DCH.Unified.Merger.PhysMergerFinal.Finish
