module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecGhost
import Mathlib.Tactic

/-! The packet locator's base pointer is determined by the supplied directory. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList DisjointCoreCreate.IndexLane
open InitLane TaggedBridgeSearch PointerBridgeSearch
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (leftRead)
open MergerReplace.Search (model atAddr)
variable {D : Directory} {b : Bool} {pkt : List Point} {ads : List ℕ} {p q : Word}

theorem inherit_base (a : Vacant h p xs) (b : Vacant h q ys) (top : first xs = first ys)
    (pts : xs.map Loc.point = ys.map Loc.point)
    (fields : CacheFields h d xs) (rows : CacheFields h d ys)
    (ok : ∀ v ∈ ys, v.base = baseOf D v.point) :
    ∀ v ∈ xs, v.base = baseOf D v.point := by
  induction xs generalizing ys p q with
  | nil => simp
  | cons v xs ih =>
    cases ys with
    | nil => contradiction
    | cons w ys =>
      obtain ⟨pt,more⟩ := List.cons.inj pts
      obtain ⟨⟨_,lk,next,_⟩,a⟩ := a
      obtain ⟨⟨_,rd,after,_⟩,b⟩ := b
      have addr : v.addr = w.addr := Word.ptr.inj top
      rw [←addr] at rd
      cases Option.some.inj (rd.symm.trans lk)
      intro u mu
      rcases List.mem_cons.mp mu with rfl|m
      · obtain ⟨_,get,_,base,_⟩ := fields u List.mem_cons_self
        obtain ⟨_,read,_,value,_⟩ := rows w List.mem_cons_self
        rw [←addr] at read
        cases Option.some.inj (read.symm.trans get)
        rw [pt,←ok w List.mem_cons_self]
        have same := base.symm.trans value
        have inj : Function.Injective optPtr := by
          intro i j
          cases i <;> cases j <;> simp [optPtr]
        exact inj same
      exact ih a b (next.symm.trans after) more (fun _ z => fields _ (.tail _ z))
        (fun _ z => rows _ (.tail _ z)) (fun _ z => ok _ (.tail _ z)) _ m

theorem first_node (top : s.reg 10 = front ads)
    (len : ads.length = vs.length) (path : PtrChainTagged s.heap (atAddr ads)
      (fun i => .ptr (atAddr (vs.map Loc.addr) i)) ⟨model (vs.map Loc.point),fun _ _ => none⟩) :
    (s.reg 10 = .nil ∧ vs = []) ∨
    ∃ i r, s.reg 10 = .ptr i ∧ s.heap.lookup i = some r ∧ r 7 = first vs := by
  rw [top]
  cases vs with
  | nil => exact .inl ⟨by rw [List.eq_nil_of_length_eq_zero len];rfl,rfl⟩
  | cons v vs =>
    have lk := path.nodeRow 0 (by simp [model])
    cases ads with
    | nil => simp at len
    | cons => exact .inr ⟨_,_,rfl,lk,rfl⟩

theorem back_base (rows : Back D d h p vs) :
    ∀ v ∈ vs, v.base = baseOf D v.point := by
  induction rows with
  | nil => simp
  | add _ _ _ _ base _ ih =>
    intro v mv
    rcases List.mem_cons.mp mv with rfl|m
    · exact base
    exact ih v m

theorem patch_origin (a : PatchRows D b false pkt f s) (pts : vs.map Loc.point = packet false b pkt)
    (cache : CacheFields s.heap b vs) (acc : PatchAccess s f vs ads) :
    ∀ v ∈ vs, v.base = baseOf D v.point := by
  obtain ⟨us,ns,k,z,g,points,_,_,len,top,sp,_,_,_,back,ed,_,_,path⟩ := a.parts
  rw [←points] at path
  have mem (i) (m : i ∈ us.map Loc.addr) : i ∈ k :=
    back.names.2 i (by rw [List.map_reverse];exact List.mem_reverse.mpr m)
  have read (i) (m : i ∈ us.map Loc.addr) : s.heap.lookup i = (z ∪ f).lookup i := by
    have hit : i ∈ z ∪ f := by
      rw [← Finmap.mem_keys,ed.1,Finmap.mem_keys]
      exact Finmap.mem_union.mpr (.inl (mem i m))
    rw [sp.eq];exact Finmap.lookup_union_right (fun h => sp.sep _ h hit)
  have vacant : Vacant (k ∪ f) .nil us := by
    simpa using PatchIndex.vacant back (g:=k ∪ f) (fun _ _ lk => leftRead lk) [] rfl (by trivial)
  have start : first vs = first us := by
    rcases first_node acc.start acc.len acc.search with ⟨h,rfl⟩|⟨i,r,h,lk,e⟩ <;>
      rcases first_node top len path with ⟨h',rfl⟩|⟨j,w,h',rd,f⟩ <;>
      rw [h] at h' <;> try contradiction
    cases Word.ptr.inj h'
    cases Option.some.inj (lk.symm.trans rd)
    exact e.symm.trans f
  refine inherit_base acc.vacant ((PatchIndex.relink vacant ed.2.2).move
    (fun v m => read _ (List.mem_map_of_mem m))) start (pts.trans points.symm) cache ?_
    (fun _ m => back_base back _ (List.mem_reverse.mpr m))
  intro v m
  obtain ⟨_,lk,key,base,side,eight,nine,info⟩ := back_pointers back v (List.mem_reverse.mpr m)
  obtain ⟨_,rd,eq,zero,four,e₈,e₉⟩ := field_two ed.2.2 (List.mem_map_of_mem m) (leftRead lk)
  exact ⟨_,(read _ (List.mem_map_of_mem m)).trans rd,eq.trans key,zero.trans base,four.trans side,
    e₈.trans eight,e₉.trans nine,info⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
