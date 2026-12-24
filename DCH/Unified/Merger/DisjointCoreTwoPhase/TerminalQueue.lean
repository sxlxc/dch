module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PhaseBank
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TerminalRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open Fusion Dispatch
open scoped Classical

namespace Phase

def FinalCell (s : State) (z : SiteData) :=
  action z = .terminal ∧ z.handle = .nil ∧ z.inner = [] ∧ SeparateBounds z ∧
    saved s (arg 1) = {z with closed := true}.flags

structure FinalQueue (s : State) (xs : List SiteData) : Prop where
  head : s.reg (port 0) = front (xs.map SiteData.addr)
  rows : Worklist s.heap xs
  cells : ∀ z ∈ xs, FinalCell s z
  distinct : (xs.flatMap SiteData.ids).Nodup
  divider : saved s (Emit.source 2) = .nil
  events : saved s (Emit.source 3) = .nil

variable {s u t : State} {xs : List SiteData} {z : SiteData} {b : Queue}

theorem FinalQueue.ready (h : FinalQueue s (z::xs)) :
    let w := front (xs.map SiteData.addr)
    ∃ p q l r, SiteReady (Phase.ready s w) z p q l r w := by
  intro w
  obtain ⟨⟨p,q,l,r,a,b,hd,lo,hi⟩,_⟩ := h.rows
  obtain ⟨tag,root,items,sep,flags⟩ := h.cells _ List.mem_cons_self
  refine ⟨p,q,l,r,h.head,hd,⟨a,lo⟩,⟨b,hi⟩,?_⟩
  intro u pop
  have keep (i : Fin R_core) (k : 10 ≤ i.val) : saved u i = saved s i := by
    rw [pop.bank,ready_fixed _ _ _ k]
  have out := TerminalStream.empty (z:=z) ((keep _ (by decide)).trans h.divider)
    ((keep _ (by decide)).trans h.events)
  obtain ⟨_,_,_,_,_,pos,seq,nd,apart,sub,fixed,ok⟩ := out
  have pre := prepare_runs (z:=z) h.head hd
  rw [tag]
  refine .terminal ⟨(congrFun pop.bank _).trans pre.2.1,?_,
    (congrFun pop.bank _).trans pre.2.2.2.1,?_,pos,seq,nd,apart,sub,fixed,ok⟩
    ((congrFun pop.bank _).trans pre.2.2.1) root (by simp [SiteData.entries,items]) items
  · rw [pop.bank]
    simp (disch := apply slots_ne;decide) only [reg_saved,Phase.ready,Store.put,Function.update_of_ne]
    exact flags
  rw [pop.heap]
  exact ⟨⟨p,q,l,r,.nil,Finmap.lookup_insert _⟩,
    ⟨a,(Finmap.lookup_insert_of_ne _ sep.1.symm).trans lo⟩,
    ⟨b,(Finmap.lookup_insert_of_ne _ sep.2.1.symm).trans hi⟩,sep.1,sep.2.1,sep.2.2⟩

theorem worklist_move {h g : Heap} (rows : Worklist h xs)
    (keep : ∀ i ∈ xs.flatMap SiteData.ids, ∀ r, h.lookup i = some r → g.lookup i = some r) :
    Worklist g xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨⟨p,q,l,r,a,b,hd,lo,hi⟩,rest⟩ := rows
    rw [List.flatMap_cons] at keep
    refine ⟨⟨p,q,l,r,a,b,keep _ ?_ _ hd,keep _ ?_ _ lo,keep _ ?_ _ hi⟩,
      ih rest (fun _ m => keep _ (List.mem_append_right _ m))⟩ <;> simp [SiteData.ids]

theorem FinalQueue.advance {p q l r w : Word} {sites : List SiteData} {spent : ℕ}
    (h : FinalQueue s (z::xs)) (data : SiteReady (Phase.ready s w) z p q l r w)
    (pop : Popped (Phase.ready s w) u z p q l r w)
    (out : LocalOutput (Phase.ready s w) u t z l r w .terminal sites spent) :
    FinalQueue t xs ∧ t.size ≤ s.size ∧ spent = 0 ∧ sites = [Archive.suspend z .nil 0 ∅] := by
  obtain ⟨⟨_,_,_,_,_,_,lk,_⟩,tail⟩ := h.rows
  have link := congrFun (Option.some.inj (data.site.symm.trans lk)) 9
  have key : saved u (Emit.source 2) = .nil := by
    rw [pop.bank,ready_fixed _ _ _ (by decide),h.divider]
  have divider := (out.fixed (Emit.source 2) (by decide) (by decide) (by decide)).trans key
  have ev := out.quiet key
  rw [pop.bank,ready_fixed _ _ _ (by decide),h.events] at ev
  have flag := out.fixed (arg 1) (by decide) (by decide) (by decide)
  rw [pop.bank] at flag
  simp (disch := apply slots_ne;decide) only [reg_saved,Phase.ready,Store.put,Function.update_of_ne] at flag
  have nd := h.distinct
  rw [List.flatMap_cons,List.nodup_append] at nd
  cases out with
  | terminal _ emit sz eq head _ _ _ _ _ _ _ _ _ frame =>
    simp only [emit,Emit.submit,Emit.ticket,key,ite_true,Nat.add_right_cancel_iff] at sz
    refine ⟨⟨head.trans link,worklist_move tail ?_,?_,nd.2.1,divider,ev⟩,sz.le.trans pop.size,
      rfl,congrArg (fun y => [y]) eq⟩
    · intro i m row read
      have far : outsideSite z i := by
        have ne (j) (hj : j ∈ z.ids) := Ne.symm (nd.2.2 j hj i m)
        exact ⟨ne _ (by simp [SiteData.ids]),ne _ (by simp [SiteData.ids]),ne _ (by simp [SiteData.ids])⟩
      apply frame _ far
      rw [pop.heap,Finmap.lookup_insert_of_ne _ far.1]
      exact read
    intro y m
    obtain ⟨tag,root,items,sep,flags⟩ := h.cells y (.tail _ m)
    exact ⟨tag,root,items,sep,flag.trans flags⟩

end Phase
end DCH.Unified.Merger.DisjointCoreTwoPhase
