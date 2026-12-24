module

public import DCH.Unified.Merger.DirectLinks.Choose
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

open Splice MergerReplaceCycle.Shared

structure Ports (t : Mem) (root pub : ℕ) (pkt : Word) (c : Cut) : Prop where
  publicPtr : t.reg 0 = .ptr pub
  packet : t.reg 1 = pkt
  core : t.reg 3 = .ptr root
  clear : t.reg 8 = .nil
  parent : t.reg 10 = .ptr c.parent
  victim : t.reg 11 = .ptr c.victim

variable {side : Bool} {h g f : Rows 10} {root pub base : ℕ} {xs ys : List Site}
    {s : State} {a : Site} {ls rs : List ℕ} {pkt : Word} {shared : Prop}

inductive Armed (g : Rows 10) (root : ℕ) (side : Bool) (xs ys : List Site)
    (a : Site) (base pub : ℕ) (pkt : Word) (shared : Prop) (s : Mem) (extra : Fin 64 → Word) : Prop
  | single {c} (x : Slot g root side xs a c) (addr : pub = a.addr)
      (absent : ¬ shared) (ports : Ports s root pub pkt c) (nil : s.reg 13 = .nil)
      (empty : c.old 4 = .nil)
  | dual {b c e} (x : Slot g root side xs a c) (y : Slot g root (!side) ys b e)
      (pair : Pair c e g base pub) (present : shared) (ports : Ports s root pub pkt c)
      (other : MergerReplaceCycle.Shared.Ports s c e)
      (twin : c.old 4 = .ptr e.victim) (pr : extra 14 = e.old 3)
      (node : extra 15 = e.old 5) (owner : extra 16 = e.old 7)

theorem Window.low (w : Window h pub root pkt a ls rs s) {t : State}
    (eq : ∀ i : Fin regs, 16 ≤ i.val → i.val ≤ 29 → t.reg i = s.reg i) :
    Window h pub root pkt a ls rs t := by
  cases w
  constructor <;> rw [eq _ (by decide) (by decide)] <;> assumption

theorem stage_runs (w : Window h pub root pkt a ls rs s)
    (pick : Choice g root side xs ys a base pub (fieldAt h a.addr 4) shared)
    (same : g.lookup a.addr = h.lookup a.addr) (heap : s.heap = g ∪ f) :
    ∃ t, (DirectLinks.stage.toRoutine 8).Runs s t 30 s.size ∧ t.heap = s.heap ∧
      t.reg 9 = s.reg 9 ∧ Window h pub root pkt a ls rs t ∧
      Armed g root side xs ys a base pub pkt shared (t.base (R:=16) (K:=64)) (t.extra (R:=16) (K:=64)) := by
  have read {c} (x : Slot g root side xs a c) : c.old 4 = fieldAt h a.addr 4 := by
    rw [fieldAt,← same,← x.addr,x.stored.victim];rfl
  have left {c} (x : Slot g root side xs a c) : s.reg 21 = prev root c.parent := by
    rw [w.prevNode,fieldAt,← same,← x.addr,x.stored.victim]
    exact x.prior
  let u := (((((s.put 0 (.ptr pub)).put 1 pkt).put 3 (.ptr root)).put 11
    (.ptr a.addr)).put 13 (s.reg 20)).put 8 .nil
  have keep (i : Fin regs) (hi : 16 ≤ i.val) :
      i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 3 ∧ i ≠ 8 ∧ i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 := by
    unfold regs at *;omega
  cases pick with
  | @single c x addr absentNil absent =>
    let t := u.put 10 (.ptr c.parent)
    have nil := w.twin.trans absentNil
    have ev : DirectLinks.stage.exec s = some t := by
      by_cases e : c.parent = root <;>
        simp +decide [DirectLinks.stage,Step.exec,Step.seqList,t,u,Store.put,
          w.shell,w.packetHead,w.core,w.edited,nil,left x,prev,e]
    refine ⟨t,(Step.sound _ _ ev).1.mono (by decide) le_rfl,rfl,rfl,w.low ?_,
      .single x addr absent ⟨rfl,rfl,rfl,rfl,rfl,congrArg Word.ptr x.addr.symm⟩ nil ((read x).trans absentNil)⟩
    intro i hi _
    obtain ⟨a,b,c,d,e,f,_,j⟩ := keep i hi
    simp [t,u,Store.put,a,b,c,d,e,f,j]
  | @dual b c e x y pair ptr present =>
    let t := ((((u.put 10 (.ptr c.parent)).put 30 (e.old 3)).put 31 (e.old 5)).put
      32 (e.old 7)).put 12 (.ptr e.parent)
    have twin := w.twin.trans ptr
    have rd : s.heap.lookup e.victim = some e.old := by
      rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some y.stored.victim),y.stored.victim]
    have ev : DirectLinks.stage.exec s = some t := by
      by_cases i : c.parent = root <;> by_cases j : e.parent = root <;>
        simp +decide [DirectLinks.stage,Step.exec,Step.seqList,t,u,Store.put,
          w.shell,w.packetHead,w.core,w.edited,twin,left x,prev,i,j,rd,y.prior]
    refine ⟨t,(Step.sound _ _ ev).1.mono (by decide) le_rfl,rfl,rfl,w.low ?_,
      .dual x y pair present ⟨rfl,rfl,rfl,rfl,rfl,congrArg Word.ptr x.addr.symm⟩
        ⟨rfl,congrArg Word.ptr x.addr.symm,rfl,twin⟩ ((read x).trans ptr) rfl rfl rfl⟩
    intro i hi hl
    have out : i ≠ 30 ∧ i ≠ 31 ∧ i ≠ 32 := by unfold regs at *;omega
    obtain ⟨a,b,c,d,e,f,k,j⟩ := keep i hi
    simp [t,u,Store.put,a,b,c,d,e,f,k,j,out.1,out.2.1,out.2.2]

end DCH.Unified.Merger.DirectLinks
