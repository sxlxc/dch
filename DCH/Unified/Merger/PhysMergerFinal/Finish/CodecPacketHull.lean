module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecFreshNames
import Mathlib.Tactic

/-! Fresh locators have no neighbors on the previous public hull. -/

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


def BlankRim (h : Heap) (v : Loc) :=
  ∃ row, h.lookup v.addr = some row ∧ row 8 = .nil ∧ row 9 = .nil

theorem back_rim (rows : Back D d h p vs) :
    ∀ v ∈ vs, BlankRim h v := by
  induction rows with
  | nil => simp
  | @add h w v vs earlier cache fresh side base _ ih =>
    intro q m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,Finmap.lookup_insert _,rfl,rfl⟩
    obtain ⟨_,lk,eq⟩ := ih q m
    have mem := Finmap.mem_of_lookup_eq_some lk
    have nc : q.addr ≠ v.cache := fun e => cache (e ▸ mem)
    have na : q.addr ≠ v.addr := fun e => fresh (Finmap.mem_insert.mpr (.inr (e ▸ mem)))
    exact ⟨_,by rw [Finmap.lookup_insert_of_ne _ na,Finmap.lookup_insert_of_ne _ nc,lk],eq⟩

theorem rim_relinked {h g : Heap} {ls ns : List ℕ}
    (rel : List.Forall₂ (fun i j => ∃ r, h.lookup i = some r ∧
      g.lookup i = some (Function.update r 5 (.ptr j))) ls ns)
    (m : v.addr ∈ ls) (prev : BlankRim h v) : BlankRim g v := by
  induction rel with
  | nil => contradiction
  | cons a _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨_,lk,l,r⟩ := prev
      obtain ⟨_,rd,out⟩ := a
      cases Option.some.inj (lk.symm.trans rd)
      exact ⟨_,out,l,r⟩
    exact ih m

theorem rim_identity (a : Vacant h p xs) (b : Vacant h q ys) (top : first xs = first ys) :
    xs.map Loc.addr = ys.map Loc.addr := by
  induction xs generalizing ys p q with
  | nil => cases ys <;> first | rfl | contradiction
  | cons v xs ih =>
    cases ys with
    | nil => contradiction
    | cons w ys =>
      obtain ⟨⟨_,lk,next,_⟩,a⟩ := a
      obtain ⟨⟨_,rd,after,_⟩,b⟩ := b
      have addr : v.addr = w.addr := Word.ptr.inj top
      rw [←addr] at rd
      cases Option.some.inj (rd.symm.trans lk)
      simp only [List.map_cons,addr,ih a b (next.symm.trans after)]

theorem patch_rim (a : PatchRows D b false pkt f s) (acc : PatchAccess s f vs ads) :
    ∀ v ∈ vs, BlankRim s.heap v := by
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
  have eq := rim_identity acc.vacant ((PatchIndex.relink vacant ed.2.2).move
    (fun v m => read _ (List.mem_map_of_mem m))) start
  intro v mv
  have pos : v.addr ∈ us.map Loc.addr := eq ▸ List.mem_map_of_mem mv
  have old : BlankRim (k ∪ f) v := by
    obtain ⟨w,mw,e⟩ := List.mem_map.mp pos
    obtain ⟨r,rd,pair⟩ := back_rim back w (List.mem_reverse.mpr mw)
    exact ⟨_,e ▸ leftRead rd,pair⟩
  rw [BlankRim,read _ pos]
  exact rim_relinked ed.2.2 pos old

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
