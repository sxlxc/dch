module

public import DCH.Merger.Machine.ScanPivotNativeProtocol
import Mathlib.Tactic

/-! Retain the charged raw creation result before the parent consumes it. The caller frame, address freshness and hidden bridge slots are preserved in the same execution. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Init

theorem raw_allocated {ids as_ : List ℕ} {t : Word}
    (packet : Nodes SharedHandle.Creation.program h t ids as_) (unique : ids.Nodup) :
    Allocated (ids.foldl (fun k i => k.erase i) h) h ids := by
  have live : ∀i∈ids,i∈h.keys := by
    clear unique
    induction packet with
    | nil => simp
    | cons lk _ _ ih =>
      intro i hi
      rcases List.mem_cons.mp hi with rfl|mem
      · exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
      · exact ih i mem
  clear packet
  induction ids generalizing h with
  | nil => exact .nil
  | cons a ids ih =>
    have tail := ih (h:=h.erase a) (List.nodup_cons.mp unique).2 (fun i hi => by
      have ne : i≠a := fun e => (List.nodup_cons.mp unique).1 (e ▸ hi)
      simpa [Finmap.mem_keys,Finmap.mem_erase,ne] using live i (.tail _ hi))
    obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp (live a List.mem_cons_self)))
    have fresh : a∉(h.erase a).keys := by simp [Finmap.mem_keys]
    have same : (h.erase a).insert a row=h := by
      apply Finmap.ext_lookup
      intro i
      by_cases eq : i=a
      · subst i; simpa using lk.symm
      · rw [Finmap.lookup_insert_of_ne _ eq,Finmap.lookup_erase_ne eq]
    have pushed := tail.push a row fresh
    rw [same] at pushed
    exact pushed

structure Initial (s : Local) (m : Memory) (I : Inputs) (dir l r : ℕ) (A B : List Cell) (es : List Item) : Prop where
  ready : Ready m I dir l r A B es
  clean : Clean m.heap I (locate es)
  frame : ∀i row,s.heap.lookup i=some row → i∉addresses A B → m.heap.lookup i=some row
  private_ : ∀i∈[dir,l,r]++es.map Item.addr,i∉s.heap.keys
  keys : m.heap.keys=insert dir (insert r (insert l s.heap.keys)) ∪ (es.map Item.addr).toFinset
  space : m.heap.keys.card≤s.size+A.length+B.length+3

theorem first_stage (legal : I.Legal)
    (lhs : s.reg 0=head A) (rhs : s.reg 1=head B) (a : Chain s.heap 1 A) (b : Chain s.heap 1 B)
    (nd : (addresses A B).Nodup) (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right) :
    ∃t m dir l r es ids,PaperReplace.buildSources.Runs s t (112*(A.length+B.length)+94)
      (s.size+2*(A.length+B.length)+3) ∧ Initial s m I dir l r A B es ∧
      t.reg 9=.ptr dir ∧ Allocated m.heap t.heap ids ∧
      Nodes SharedHandle.Creation.program t.heap (t.reg 2) ids (I.visible.map (locate es)) := by
  obtain ⟨res,ev,dir,l,r,es,state,vals,work,peak,space,keys,fresh,frame,hidden⟩ :=
    run_framed_clean ⟨s.reg,s.heap⟩ I legal A B lhs rhs a b nd pa pb
  obtain ⟨last,call,⟨ids,nodes,unique,heap⟩,time,size⟩ := ev
  let t : Local := ⟨last.reg,last.heap⟩
  have al : Allocated res.state.heap last.heap ids := by rw [heap];exact raw_allocated nodes unique
  have run : PaperReplace.buildSources.Runs s t call.time call.space :=
    ⟨last.pc,call.halted,Branch.trace_call call⟩
  have root := state.roots.current
  rw [heap] at root
  rw [vals] at nodes
  exact ⟨t,_,dir,l,r,es,ids,run.mono (time ▸ work) (size ▸ peak),
    ⟨state,hidden,frame,fresh,keys,space⟩,root,al,nodes⟩

theorem adapter_root {t : Local} {k p : ℕ} (run : MergerOutput.adapter.Runs s t k p) :
    t.reg 9=s.reg 9 := by
  obtain ⟨_,_,trace⟩ := run
  exact trace_reg (M:=MergerOutput.adapter.machine) 9 trace
    (static_reg MergerOutput.blocks 9 (by intro i;fin_cases i <;> decide))

end Init

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
