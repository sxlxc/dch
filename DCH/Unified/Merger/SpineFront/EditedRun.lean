module
public import DCH.Unified.Merger.SpineFront.Edited
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Crossing ArchivePath Extract CutList
variable {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s : FrontMem} {D : Directory}

set_option maxRecDepth 4096 in
theorem edited_runs_at {x : Data} (at_ : SpineCore.AtView D root I K u k h x p)
    (edit : PerturbedEdit I K b p xs J G flip)
    (guards : EditGuardsAt x root u h I J K G b flip p xs)
    (sp : Split s.heap h f) (ptr : s.reg (arg 2) = .ptr (u p))
    (top : s.reg (arg 31) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (arg 1)) flip xs) :
    ∃ t owned ext data a lo hi rows l r u' vs,
      (readyRoutine flip).Runs s t (readyTime flip xs) (frontPeak I xs f) ∧
      Edited root I J K G u u' b flip p xs h f s t owned ext x data a lo hi rows l r vs := by
  obtain ⟨v,owned,g,data,a,lo,hi,rows,l,r,u',vs,go,out,snap,base,old,tab,live,ov,idx,cache⟩ :=
    indexedEdit_runs_at at_ edit guards sp ptr top dir pkt
  obtain ⟨_,before,post,change⟩ := out.slab
  obtain ⟨part,sep⟩ := out.split.swap out.disjoint
  obtain ⟨t,ext,call,final,same,events⟩ :=
    post.stage_run change live ov edit snap cache out.saved part sep
  obtain ⟨y,cleaned,regs,row,bl,wash,log,cover⟩ := events.events
  obtain ⟨split,dis⟩ := final.swap sep
  have split' : Split t.heap owned (ext ∪ f) := split
  obtain ⟨_,_,div⟩ := post.detached
  have read (i) (m : i ∈ (rows.map Prod.snd).flatMap SiteData.ids) :
      t.heap.lookup i = owned.lookup i := by
    rw [split'.eq,Finmap.lookup_union_left (show i ∈ owned by
      rw [←Finmap.mem_keys,div.keys];exact List.mem_toFinset.mpr m)]
  obtain ⟨pins,names⟩ := out.disconnect_pins live ov bl edit (dst:=ext) fun i off no =>
    (log.same i off.1 off.2).trans (wash.same _ no)
  have reg : (low (core (frontBase t))).reg = (low (core (frontBase v))).reg := by
    funext i;exact congrFun same (main (Fin.castAdd 16 i))
  have alive d v := post.final_lane (v:=v) change live ov events edit
    (rows_disjoint_union_right.mp out.split.sep).1 out.model d
  have reads v := post.outer_cache (v:=v) change live ov events edit
  have idxs v := post.index_result (v:=v) change live ov events edit
  refine ⟨t,owned,ext,data,a,lo,hi,rows,l,r,u',vs,(Routine.seq_runs (arg 19) go call).mono
    le_rfl (max_le le_rfl go.output_size),⟨⟨⟨_,_,_,_,_,_,out,snap,bl,wash.same,log,same,_,_,
      live,ov,idx⟩,split',dis,
    pins,out.model,out.patch edit,names,out.saved.keep (fun i _ => congrFun reg i),
    (congrFun same (main 1)).trans out.head,
    Cursor.moveRows div.queue (fun i m => read _ ((Cursor.subkeys _).subset m)),
    fun z m => RetireQueue.move_closed (div.closed z m) fun i n => read _ (List.mem_flatMap.mpr
      ⟨_,m,n⟩),?_,?_⟩,alive,reads,⟨_,_,_,_,live,ov,snap,fun v m ok => idxs v m ok⟩,
      ⟨_,_,_,_,_,_,live,ov,out,snap,events⟩⟩⟩
  · intro z mz o own mo i mi
    have sel := (snap.image z.addr).mpr (ownerSites_iff.mpr ⟨_,mz,_,own,mo,rfl⟩)
    have free := log.released i ⟨_,mz,sel,mi⟩
    have box := (post.archives_after change edit).stock z mz o own
    obtain ⟨_,frag,_⟩ := (box.build (site_unique live.graph mz).1).parts
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp ((frag.mem i).mpr mi)
    have off := part.sep i (Finmap.mem_of_lookup_eq_some (frag.read _ _ rd))
    rw [final.eq,Finmap.mem_union]
    exact not_or.mpr ⟨free,off⟩
  have := out.credit
  have := owner_budget flip xs
  omega

theorem edited_runs (rep : SpineCoreRep D root I K u k h)
    (edit : PerturbedEdit I K b p xs J G flip)
    (guards : EditGuards root u h I J K G b flip p xs)
    (sp : Split s.heap h f) (ptr : s.reg (arg 2) = .ptr (u p))
    (top : s.reg (arg 31) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (arg 1)) flip xs) :
    ∃ t owned ext x data a lo hi rows l r u' vs,
      (readyRoutine flip).Runs s t (readyTime flip xs) (frontPeak I xs f) ∧
      Edited root I J K G u u' b flip p xs h f s t owned ext x data a lo hi rows l r vs := by
  obtain ⟨x,at_⟩ := rep.layout
  obtain ⟨t,owned,ext,rest⟩ := edited_runs_at (s:=s)
    ((show SpineCore.AtGraph D root I K u k h x from at_).view p) edit (guards.on x) sp ptr top dir pkt
  exact ⟨t,owned,ext,x,rest⟩

end DCH.Unified.Merger.SpineFront
