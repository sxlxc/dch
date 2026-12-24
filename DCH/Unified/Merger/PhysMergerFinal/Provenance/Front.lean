module
public import DCH.Unified.Merger.SpineFront.ShortcutTargets
public import DCH.Unified.Merger.SpineFront.PostFront
public import DCH.Unified.Merger.SpineFront.PublishedLanes
import Mathlib.Tactic

/-! Retain the manipulation of the old pointer rows before the register bank is cleared. -/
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
theorem audited_ports_at {x : Data} (at_ : SpineCore.AtView D root I K u k h x p)
    (edit : PerturbedEdit I K b p xs J G flip)
    (guards : EditGuardsAt x root u h I J K G b flip p xs)
    (sp : Split s.heap h f) (ptr : s.reg (arg 2) = .ptr (u p))
    (top : s.reg (arg 31) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (arg 1)) flip xs) :
    ∃ t owned ext data a lo hi rows l r u' vs,
      (spineFrontRoutine flip).Runs s t (workFront flip xs) (C_spine * volume I + C_front_space * (1 + xs.length) + f.keys.card) ∧
      PostFront root I J K G u u' b flip p xs h f s t owned ext x data a lo hi rows l r vs ∧
      t.reg (arg 126) = .ptr lo.addr ∧ t.reg (arg 127) = .ptr hi.addr ∧
      ∃ raw y, Edited root I J K G u u' b flip p xs h f s y owned ext x raw a lo hi rows l r vs ∧
        data.lane = raw.lane ∧ data.cuts = raw.cuts ∧ core (frontBase t) = core (frontBase y) := by
  obtain ⟨y,owned,ext,raw,a,lo,hi,rows,l,r,u',vs,run,out⟩ :=
    edited_runs_at at_ edit guards sp ptr top dir pkt
  obtain ⟨t,finish,eq,blank⟩ := blankBank_runs y
  have hp : t.heap = y.heap := congrArg (fun m : Machine => m.heap) eq
  obtain ⟨data,lane,cuts,archives,chains,tag,model⟩ := out.publish edit
  obtain ⟨_,_,post⟩ := out.slab
  obtain ⟨_,_,div⟩ := post.detached
  obtain ⟨_,_,_,_,_,_,_,_,guard,_⟩ := out.audit
  obtain ⟨walk,owners⟩ := out.outer edit
  have saved : Saved (low (core (frontBase t))) h root l (ids rows) r := by
    rw [eq];exact out.saved
  have hd : t.reg (arg 1) = front (ids rows) := by
    change (core (frontBase t)).reg 1 = _
    rw [eq];exact out.head
  have pins : SurvivingCutPins data ext := by
    unfold SurvivingCutPins
    rw [lane,cuts];exact out.pins
  have work := (Routine.seq_runs (arg 19) run finish).mono le_rfl (max_le le_rfl run.output_size)
  have ptrs : t.reg (arg 126) = .ptr lo.addr ∧ t.reg (arg 127) = .ptr hi.addr := by
    obtain ⟨v,_,_,_,_,_,q,_,_,_,_,same,_⟩ := out.trace
    change (core (frontBase t)).reg 126 = _ ∧ (core (frontBase t)).reg 127 = _
    rw [eq]
    exact ⟨(congrFun same (main 126)).trans q.candidates.before,
      (congrFun same (main 127)).trans q.candidates.after⟩
  refine ⟨t,owned,ext,data,a,lo,hi,rows,l,r,u',vs,work,?_,ptrs.1,ptrs.2,raw,y,out,lane,cuts,eq⟩
  refine ⟨sp,out.slab,hp.symm ▸ out.split,
    out.disjoint,out.footprint edit,div.keys,post.interval,out.contiguous,post.small,post.clean,saved,hd,
    hp.symm ▸ out.queue,?_,post.reverse,model,guard.expiry,pins,?_,out.names,tag,?_,?_,?_,?_,
    archives,out.plain_eq archives,?_,chains,walk,owners,out.cache,out.links edit,?_,out.indices,search model.src tag blank,blank,?_⟩
  · rw [hp];exact out.closed
  · rw [lane];exact out.patch
  · rw [lane];exact out.live
  · rw [lane] at tag ⊢; exact fun d => out.lanes edit d (tag d)
  · rw [lane,cuts];exact out.targets edit
  · rw [lane]
    intro d v m
    obtain ⟨_,lk,base,side,node,_⟩ := out.nodes edit d v m
    exact ⟨_,lk,base,side,node⟩
  · rw [archives];exact out.residents edit
  · rw [hp];exact out.released
  have := guard.credit
  have := front_budget flip xs
  omega

theorem audited_ports (rep : SpineCoreRep D root I K u k h)
    (edit : PerturbedEdit I K b p xs J G flip)
    (guards : EditGuards root u h I J K G b flip p xs)
    (sp : Split s.heap h f) (ptr : s.reg (arg 2) = .ptr (u p))
    (top : s.reg (arg 31) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (arg 1)) flip xs) :
    ∃ t owned ext x data a lo hi rows l r u' vs,
      (spineFrontRoutine flip).Runs s t (workFront flip xs) (C_spine * volume I + C_front_space * (1 + xs.length) + f.keys.card) ∧
      PostFront root I J K G u u' b flip p xs h f s t owned ext x data a lo hi rows l r vs ∧
      t.reg (arg 126) = .ptr lo.addr ∧ t.reg (arg 127) = .ptr hi.addr ∧
      ∃ raw y, Edited root I J K G u u' b flip p xs h f s y owned ext x raw a lo hi rows l r vs ∧
        data.lane = raw.lane ∧ data.cuts = raw.cuts ∧ core (frontBase t) = core (frontBase y) := by
  obtain ⟨x,at_⟩ := rep.layout
  obtain ⟨t,owned,ext,rest⟩ := audited_ports_at (s:=s)
    ((show SpineCore.AtGraph D root I K u k h x from at_).view p) edit (guards.on x) sp ptr top dir pkt
  exact ⟨t,owned,ext,x,rest⟩

end DCH.Unified.Merger.SpineFront
