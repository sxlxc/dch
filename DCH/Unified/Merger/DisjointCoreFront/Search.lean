module
public import DCH.Unified.Merger.DisjointCoreFront.Focus
public import DCH.Unified.Merger.TaggedBridgeSearch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open TaggedBridgeSearch PointerBridgeSearch
open MergerReplace.Search (atAddr model)
open TieBookWrapper (Split sepKeys)

variable {h : Heap} {a b : ℕ → ℕ} {tag rev : ℕ → Word} {A B : SymChain}

theorem same_chain_keys (ha : PtrChainTagged h a tag A) (hb : PtrChainTagged h b rev B)
    (head : cursor a A.length 0 = cursor b B.length 0) :
    chainKeys a A.length = chainKeys b B.length := by
  have cur (i : ℕ) (l : i ≤ A.length) (r : i ≤ B.length) :
      cursor a A.length i = cursor b B.length i := by
    induction i with
    | zero => exact head
    | succ i ih =>
      have eq := ih (by omega) (by omega)
      rw [cursor,cursor,ite_eq_right (by omega),ite_eq_right (by omega)] at eq
      have one := ha.nodeRow i l
      rw [Word.ptr.inj eq] at one
      exact congrFun (Option.some.inj (one.symm.trans (hb.nodeRow i r))) 4
  have len : A.length = B.length := by
    rcases lt_trichotomy A.length B.length with lt|e|gt
    · simpa [cursor,lt.ne] using cur A.length le_rfl lt.le
    · exact e
    simpa [cursor,gt.ne] using cur B.length gt.le le_rfl
  unfold chainKeys
  rw [len]
  apply Finset.image_congr
  intro i m
  have r := Finset.mem_range.mp m
  have l := r.trans_eq len.symm
  have eq := cur i l.le r.le
  simpa [cursor,l.ne,r.ne] using eq

private theorem realize (tag : ℕ → Word) (layout : Layout a A.model A.jump) :
    ∃ z : Heap, z.keys = chainKeys a A.length ∧ PtrChainTagged z a tag A := by
  let edits := fun i f => some (taggedRow a tag A i f)
  let z := Patch.install a edits ∅ (List.range A.length)
  have live : PtrChainTagged z a tag A := by
    refine ⟨layout,fun i hi => ?_⟩
    exact Patch.install_lookup layout edits _ (fun _ m => List.mem_range.mp m)
      (List.mem_range.mpr hi)
  refine ⟨z,?_,live⟩
  ext i
  constructor
  · intro m
    by_contra no
    have lk : z.lookup i = none := (Patch.install_frame edits _ i (fun j hj eq =>
      no (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (List.mem_range.mp hj),eq.symm⟩))).trans
        (Finmap.lookup_empty _)
    exact Finmap.lookup_eq_none.mp lk (Finmap.mem_keys.mp m)
  rintro m
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp m
  exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (live.nodeRow j (Finset.mem_range.mp hj)))

theorem replace_search {P : Heap → Prop} (part : Focus P (search.owns (cursor a A.length 0)) h)
    (orig : PtrChainTagged h a tag A) {j : Links} (layout : Layout a A.model j) :
    ∃ z : Heap, z.keys = h.keys ∧ P z ∧ PtrChainTagged z a tag ⟨A.model,j⟩ ∧
      ∀ i ∉ chainKeys a A.length, z.lookup i = h.lookup i := by
  obtain ⟨g,f,cut,⟨b,rev,B,old,keys,head⟩,back⟩ := part
  have both : PtrChainTagged h b rev B :=
    ⟨old.toLayout,fun i hi => cut.read (old.nodeRow i hi)⟩
  have same := (same_chain_keys orig both head).trans keys.symm
  obtain ⟨z,dom,live⟩ := realize (A:=⟨A.model,j⟩) tag layout
  have eq := dom.trans same
  refine ⟨z ∪ f,by rw [cut.eq,Finmap.keys_union,Finmap.keys_union,eq],
    back _ eq ⟨_,_,_,live,dom,rfl⟩,⟨layout,fun i hi => leftRead (live.nodeRow i hi)⟩,?_⟩
  intro i m
  rw [cut.eq,Finmap.lookup_union_right,Finmap.lookup_union_right]
  · rwa [← Finmap.mem_keys,← same]
  rwa [← Finmap.mem_keys,eq,← same]

end DCH.Unified.Merger.DisjointCoreFront
