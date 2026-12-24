module
public import DCH.Unified.Merger.DisjointCoreFront.Accounting
public import DCH.Unified.Merger.DisjointCoreCreate.AllocateLane
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront.PatchIndex
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

open DisjointCore InitLane DisjointCoreCreate.IndexLane
open DCH.JoinDelete.Physical (Directory)
open MergerReplace.Search (atAddr model)
open TieBookWrapper (leftRead rightRead)
variable {b low : Bool} {d : Directory} {s : Mem} {f h g : Heap}
  {w : Word} {vs : List Loc} {xs : List Point} {ads : List ℕ}


theorem vacant (a : Back d b h w vs) (sub : SymbolicCreate.HeapSub h g)
    (tail : List Loc) (end_ : w = first tail) (ok : Vacant g (first vs) tail) :
    Vacant g .nil (vs.reverse ++ tail) := by
  induction a generalizing tail with
  | nil => exact ok
  | @add h w v vs _ fr fresh _ _ clean ih =>
    have read := sub v.addr _ (Finmap.lookup_insert _)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ih ?_ _ rfl ⟨⟨_,read,end_,rfl,rfl,by rw [clean.2];rfl⟩,ok⟩
    intro i r lk
    have m := Finmap.mem_of_lookup_eq_some lk
    have e : i ≠ v.addr := fun e => fresh (Finmap.mem_insert.mpr (.inr (e ▸ m)))
    have k : i ≠ v.cache := fun e => fr (e ▸ m)
    exact sub _ _ ((Finmap.lookup_insert_of_ne _ e).trans
      ((Finmap.lookup_insert_of_ne _ k).trans lk))

theorem relink (a : Vacant h w vs)
    (ed : List.Forall₂ (fun l a => ∃ r, h.lookup l = some r ∧
      g.lookup l = some (Function.update r 5 (.ptr a))) (vs.map Loc.addr) ads) :
    Vacant g w vs := by
  induction vs generalizing w ads with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨⟨r,lk,n,p,e,c⟩,tail⟩ := a
    cases ed with
    | cons hd next_ =>
      obtain ⟨_,rd,get⟩ := hd
      obtain rfl := Option.some.inj (rd.symm.trans lk)
      exact ⟨⟨_,get,n,p,e,c⟩,ih tail next_⟩

theorem prepare (a : PatchRows d b low xs f s) :
    ∃ vs : List Loc, vs.map Loc.point = packet low b xs ∧ (vs.map Loc.addr).Nodup ∧
      Vacant s.heap .nil vs ∧ ((s.reg 10 = .nil ∧ vs = []) ∨
        ∃ i r, s.reg 10 = .ptr i ∧ s.heap.lookup i = some r ∧ r 7 = first vs) := by
  obtain ⟨vs,ads,k,z,u,pts,nd,_,len,top,sp,_,_,_,back,ed,_,_,path⟩ := a.parts
  have old : Vacant (k ∪ f) .nil vs := by
    simpa using vacant back (g:=k ∪ f) (fun _ _ lk => leftRead lk) [] rfl (by trivial)
  have after_ := relink old ed.2.2
  have live : Vacant s.heap .nil vs := by
    apply after_.move
    intro v m
    rw [sp.eq]
    have mem : v.addr ∈ z ∪ f := by
      rw [← Finmap.mem_keys,ed.1,Finmap.mem_keys]
      exact Finmap.mem_union.mpr (.inl (back.names.2 _ (List.mem_map_of_mem (List.mem_reverse.mpr m))))
    exact Finmap.lookup_union_right (fun h => sp.sep _ h mem)
  refine ⟨vs,pts,nd,live,?_⟩
  rw [top]
  rw [← pts] at path
  cases vs with
  | nil =>
    have emp := List.eq_nil_of_length_eq_zero len
    exact .inl ⟨by rw [emp];rfl,rfl⟩
  | cons v vs =>
    have lk := path.nodeRow 0 (by simp [model])
    cases ads with
    | nil => simp at len
    | cons => exact .inr ⟨_,_,rfl,lk,rfl⟩

end DCH.Unified.Merger.DisjointCoreFront.PatchIndex
