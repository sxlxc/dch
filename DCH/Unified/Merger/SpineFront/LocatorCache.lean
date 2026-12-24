module
public import DCH.Unified.Merger.SpineFront.CutRun
public import DCH.Unified.Merger.DisjointCoreWindow.EarlyMark
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open InitLane TaggedBridgeSearch PointerBridgeSearch DisjointCoreCreate.IndexLane
open TieBookWrapper (Mem leftRead rightRead)
open MergerReplace.Search (model atAddr)


def LocCaches (h : Heap) (vs : List Loc) :=
  ∀ v ∈ vs, ∃ r, h.lookup v.addr = some r ∧ r 2 = .ptr v.cache

def CacheFields (h : Heap) (b : Bool) (vs : List Loc) :=
  ∀ v ∈ vs, ∃ r, h.lookup v.addr = some r ∧ r 2 = .ptr v.cache ∧
    r 0 = optPtr v.base ∧ r 4 = TieBookWrapper.bit b ∧ r 8 = .nil ∧ r 9 = .nil ∧ v.side = b ∧ (v.base = none ↔ v.virtual = true)

def PacketBases (D : Directory) (vs : List Loc) : Prop :=
  ∀ v ∈ vs, ∀ i ∈ v.base, i = D.base v.point.pt

theorem back_bases {d b h w vs} (bk : Back d b h w vs) : PacketBases d vs := by
  induction bk with
  | nil => intro _ m; contradiction
  | @add h w v vs earlier cache fresh side base _ ih =>
    intro q m i mi
    rcases List.mem_cons.mp m with rfl|m
    · rw [base] at mi
      unfold baseOf at mi
      cases eq : q.point.tag <;> simp [eq] at mi <;> exact mi.symm
    exact ih q m i mi

theorem back_pointers {d b h w vs} (bk : Back d b h w vs) : CacheFields h b vs := by
  induction bk with
  | nil => intro _ m;contradiction
  | @add h w v vs earlier cache fresh side base _ ih =>
    intro q m
    rcases List.mem_cons.mp m with rfl|m
    · refine ⟨_,Finmap.lookup_insert _,rfl,rfl,congrArg TieBookWrapper.bit side,rfl,rfl,side,?_⟩
      rw [base];unfold baseOf Loc.virtual;cases q.point.tag <;> simp
    obtain ⟨_,lk,eq⟩ := ih q m
    have mem := Finmap.mem_of_lookup_eq_some lk
    have nc : q.addr ≠ v.cache := fun e => cache (e ▸ mem)
    have na : q.addr ≠ v.addr := fun e => fresh (Finmap.mem_insert.mpr (.inr (e ▸ mem)))
    exact ⟨_,by rw [Finmap.lookup_insert_of_ne _ na,Finmap.lookup_insert_of_ne _ nc,lk],eq⟩

theorem field_two {h g : Heap} {ls ns : List ℕ}
    (rel : List.Forall₂ (fun i j => ∃ r, h.lookup i = some r ∧
      g.lookup i = some (Function.update r 5 (.ptr j))) ls ns)
    {i} (m : i ∈ ls) {r : Row} (lk : h.lookup i = some r) :
    ∃ q, g.lookup i = some q ∧ q 2 = r 2 ∧ q 0 = r 0 ∧ q 4 = r 4 ∧ q 8 = r 8 ∧ q 9 = r 9 := by
  induction rel with
  | nil => contradiction
  | cons a _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨_,rd,out⟩ := a
      cases Option.some.inj (lk.symm.trans rd)
      exact ⟨_,out,rfl,rfl,rfl,rfl,rfl⟩
    exact ih m

variable {D : Directory} {b : Bool} {xs : List Point} {s : Mem} {f : Heap}

theorem cache_access (a : PatchRows D b false xs f s) :
    ∃ vs ads, vs.map Loc.point = packet false b xs ∧ CacheFields s.heap b vs ∧ PacketBases D vs ∧ PatchAccess s f vs ads := by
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
  refine ⟨vs,ads,pts,?_,fun v m => back_bases back v (List.mem_reverse.mpr m),nd,(PatchIndex.relink vacant ed.2.2).move (fun v m =>
    read _ (List.mem_map_of_mem m)),top,len,path,
    fun v m => sep _ (mem _ (List.mem_map_of_mem m)),?_,?_,?_⟩
  · intro v m
    obtain ⟨_,lk,key,base,side,eight,nine,info⟩ := back_pointers back v (List.mem_reverse.mpr m)
    obtain ⟨_,rd,eq,zero,four,e₈,e₉⟩ := field_two ed.2.2 (List.mem_map_of_mem m) (leftRead lk)
    exact ⟨_,(read _ (List.mem_map_of_mem m)).trans rd,eq.trans key,zero.trans base,four.trans side,
      e₈.trans eight,e₉.trans nine,info⟩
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

end DCH.Unified.Merger.SpineFront
