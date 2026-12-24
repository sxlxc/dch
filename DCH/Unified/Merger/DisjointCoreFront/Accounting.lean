module
public import DCH.Unified.Merger.DisjointCoreFront.Patch
public import DCH.Unified.Merger.DisjointCoreFront.Retire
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
open DCH.JoinDelete.Physical (Directory)
open InitLane
open TieBookWrapper (Mem)
variable {d : Directory} {b low : Bool} {xs : List Point} {t : Mem} {f h : Heap}

theorem rest_size {a : Anchors} (rd : Readable h a) :
    (a.rest h).keys.card + 3 = h.keys.card := by
  obtain ⟨_,lk,_⟩ := rd.node
  obtain ⟨nc,nl,cl⟩ := rd.distinct
  have hn := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  have hc := Finset.mem_erase.mpr ⟨nc,Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd.cache)⟩
  have hl := Finset.mem_erase.mpr ⟨cl,Finset.mem_erase.mpr
    ⟨nl,Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd.loc)⟩⟩
  simp only [Anchors.rest,Finmap.keys_erase]
  have one := Finset.card_erase_add_one hn
  have two := Finset.card_erase_add_one hc
  have three := Finset.card_erase_add_one hl
  omega

theorem back_size {w : Word} {vs : List Loc} (made : Back d b h w vs) :
    h.keys.card = 2 * vs.length := by
  induction made with
  | nil => simp
  | add _ fr fresh _ _ _ ih =>
    rw [keys_insert_card_of_notMem _ (by rwa [Finmap.mem_keys]),
      keys_insert_card_of_notMem _ (by rwa [Finmap.mem_keys]),List.length_cons]
    omega

theorem PatchRows.size (rows : PatchRows d b low xs f t) :
    t.size = f.keys.card + 3*xs.length := by
  obtain ⟨vs,ads,a,z,g,pts,_,nd,len,head,part,sep,_,keys,back,_,_,
    ⟨u,rev,A,old,dom,top⟩,live⟩ := rows.parts
  have full : PtrChainTagged t.heap u rev A :=
    ⟨old.toLayout,fun i hi => part.read (old.nodeRow i hi)⟩
  have size : vs.length = xs.length := by simpa [packet] using congrArg List.length pts
  have n : (model (packet low b xs)).length = ads.length := by simp [model,packet,len,size]
  have start : cursor u A.length 0 =
      cursor (atAddr ads) (model (packet low b xs)).length 0 := by
    rw [← top,head,n]
    cases ads <;> rfl
  have eq := same_chain_keys full live start
  change chainKeys u A.length = chainKeys (atAddr ads) (model (packet low b xs)).length at eq
  rw [n,chainKeys_list] at eq
  rw [Store.size,part.size,rows_union_card sep,← keys,back_size back,List.length_reverse,
    dom,eq,List.toFinset_card_of_nodup nd,len]
  omega

theorem PatchRows.frame (rows : PatchRows d b low xs f t) :
    ∃ a, Split t.heap a f ∧ a.keys.card = 3*xs.length := by
  have size := rows.size
  obtain ⟨_,_,_,z,g,_,_,_,_,_,part,sep,_⟩ := rows.parts
  have split : Split t.heap (g ∪ z) f := by
    exact ⟨part.eq.trans Finmap.union_assoc.symm,rows_disjoint_union_left.mpr ⟨(rows_disjoint_union_right.mp part.sep).2,sep⟩⟩
  rw [Store.size,split.size] at size
  exact ⟨_,split,by omega⟩

end DCH.Unified.Merger.DisjointCoreFront
