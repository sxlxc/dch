module
public import DCH.Unified.Merger.DisjointCoreWindow.PatchCache
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open InitLane TaggedBridgeSearch PointerBridgeSearch DisjointCoreCreate.IndexLane
open TieBookWrapper (Mem leftRead rightRead)
open MergerReplace.Search (model atAddr)

structure PatchAccess (s : Mem) (f : Heap) (vs : List Loc) (ads : List ℕ) : Prop where
  locators : (vs.map Loc.addr).Nodup
  vacant : Vacant s.heap .nil vs
  start : s.reg 10 = front ads
  len : ads.length = vs.length
  search : PtrChainTagged s.heap (atAddr ads) (fun i => .ptr (atAddr (vs.map Loc.addr) i))
    ⟨model (vs.map Loc.point),fun _ _ => none⟩
  locOut : ∀ v ∈ vs, v.addr ∉ f
  nodeOut : ∀ i ∈ ads, i ∉ f ∧ i ∉ vs.map Loc.addr
  caches : ∀ v ∈ vs, s.heap.lookup v.cache = some (cacheRow v) ∧
    v.cache ∉ vs.map Loc.addr ∧ v.cache ∉ f
  paired : List.Forall₂ (fun i j => ∃ r, s.heap.lookup i = some r ∧ r 5 = .ptr j)
    (vs.map Loc.addr) ads

variable {D : Directory} {b : Bool} {xs : List Point} {s : Mem} {f : Heap}

theorem access (a : PatchRows D b false xs f s) :
    ∃ vs ads, vs.map Loc.point = packet false b xs ∧ PatchAccess s f vs ads := by
  obtain ⟨vs,ads,k,z,g,pts,nd,_,len,top,sp,_,sep,keys,back,ed,_,
    ⟨u,rev,A,old,dom,head⟩,path⟩ := a.parts
  rw [← pts] at path
  have mem (i) (m : i ∈ vs.map Loc.addr) : i ∈ k :=
    back.names.2 i (by rw [List.map_reverse];exact List.mem_reverse.mpr m)
  have where_ (i) (m : i ∈ vs.map Loc.addr) : i ∈ z ∪ f := by
    rw [← Finmap.mem_keys,ed.1,Finmap.mem_keys]
    exact Finmap.mem_union.mpr (.inl (mem i m))
  have read (i) (m : i ∈ vs.map Loc.addr) : s.heap.lookup i = (z ∪ f).lookup i := by
    rw [sp.eq];exact Finmap.lookup_union_right (fun h => sp.sep _ h (where_ i m))
  have full : PtrChainTagged s.heap u rev A :=
    ⟨old.toLayout,fun i hi => sp.read (old.nodeRow i hi)⟩
  have n : (model (vs.map Loc.point)).length = ads.length := by simp [model,len]
  have start : cursor u A.length 0 = cursor (atAddr ads) (model (vs.map Loc.point)).length 0 := by
    rw [← head,top,n];cases ads <;> rfl
  have eq := same_chain_keys full path start
  change chainKeys u A.length = chainKeys (atAddr ads) (model (vs.map Loc.point)).length at eq
  rw [n,chainKeys_list] at eq
  have vacant : Vacant (k ∪ f) .nil vs := by
    simpa using PatchIndex.vacant back (g:=k ∪ f) (fun _ _ lk => leftRead lk) [] rfl (by trivial)
  refine ⟨vs,ads,pts,nd,(PatchIndex.relink vacant ed.2.2).move (fun v m =>
    read _ (List.mem_map_of_mem m)),top,len,path,
    fun v m => sep _ (mem _ (List.mem_map_of_mem m)),?_,?_,?_⟩
  · intro i hit
    have gmem : i ∈ g := by rwa [← Finmap.mem_keys,dom,eq,List.mem_toFinset]
    exact ⟨fun m => sp.sep _ gmem (Finmap.mem_union.mpr (.inr m)),
      fun m => sp.sep _ gmem (where_ _ m)⟩
  · intro v mv
    obtain ⟨lk,off⟩ := back_cache back v (List.mem_reverse.mpr mv)
    rw [List.map_reverse,List.mem_reverse] at off
    have old := Finmap.mem_of_lookup_eq_some lk
    have sub : v.cache ∈ z ∪ f := by
      rw [← Finmap.mem_keys,ed.1,Finmap.mem_keys]
      exact Finmap.mem_union.mpr (.inl old)
    rw [sp.eq,Finmap.lookup_union_right (fun n => sp.sep _ n sub),ed.2.1 _ off]
    exact ⟨leftRead lk,off,sep _ old⟩
  have imp {ls js : List ℕ} (sub : ls ⊆ vs.map Loc.addr)
      (rel : List.Forall₂ (fun i j => ∃ r, (k ∪ f).lookup i = some r ∧
        (z ∪ f).lookup i = some (Function.update r 5 (.ptr j))) ls js) :
      List.Forall₂ (fun i j => ∃ r, s.heap.lookup i = some r ∧ r 5 = .ptr j) ls js := by
    induction rel with
    | nil => exact .nil
    | cons h _ ih =>
      obtain ⟨r,_,lk⟩ := h
      exact .cons ⟨_,(read _ (sub List.mem_cons_self)).trans lk,Function.update_self ..⟩
        (ih (fun _ m => sub (.tail _ m)))
  exact imp (List.Subset.refl _) ed.2.2

end DCH.Unified.Merger.DisjointCoreWindow
