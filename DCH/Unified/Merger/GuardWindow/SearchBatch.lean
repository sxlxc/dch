module

public import DCH.Unified.Merger.GuardWindow.Stack
public import DCH.Unified.Merger.GuardWindow.Locate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Batch
open Queue

abbrev Width := 16 + (Queue.R + 16)
def program : Routine Width 10 := Banks.join Saved.loop (Banks.join drain Saved.restore 8)
  (Banks.right Queue.R 16 8)

structure Plan where
  cells : Rows 10
  live : Rows 10
  frame : Rows 10
  active : Rows 10
  base : Rows 10
  ads : List ℕ
  qs : List Ticket
  pool : Finset Point
  first : Word
  last : Word
  x : Fin 16 → Word
  y : Fin Queue.R → Word
  z : Fin 16 → Word
  saved : Saved.Walk (cells ∪ live) first .nil active last ads.length
  sep : cells.Disjoint live
  dis : (cells ∪ live).Disjoint frame
  keys : cells.keys = ads.toFinset
  nd : ads.Nodup
  path : Spine 3 cells first ads
  cap : ads.length ≤ 12
  ts : Tape (active ∪ frame) base pool qs
  inc : Seed.Contains base (active ∪ frame)
  apart : ∀ i ∈ touched qs, i ∉ base
  away : ∀ i ∈ touched qs, i ∉ active
  unique : (touched qs).Nodup
  start : x 0 = first ∧ x 6 = .nil ∧ x 8 = .nil
  args : y cursor = headQ qs ∧ y null = .nil
  undo : z 0 = last ∧ z 6 = .nil ∧ z 8 = .nil

variable (a : Plan)

def Plan.heap := a.cells ∪ a.live ∪ a.frame
def Plan.ports := (Banks.store a.x (Banks.store a.y a.z a.heap).reg a.heap).reg
def Plan.after (rs : List SearchResult) := a.live ∪ writeAll a.frame a.qs rs
def Plan.price (rs : List SearchResult) := 51*a.ads.length+8+cost rs

theorem runs :
    ∃ t rs, program.Runs ⟨a.ports,a.heap⟩ t (a.price rs) a.heap.keys.card ∧
      t.heap = a.after rs ∧ List.Forall₂ Sound a.qs rs ∧
      t.heap.keys = (a.live ∪ a.frame).keys \ (a.qs.map Ticket.addr).toFinset := by
  obtain ⟨u,install,eq,_⟩ := a.saved.runs (s:=⟨a.x,a.heap⟩) (f:=a.frame) rfl
    a.start.1 a.start.2.1 a.start.2.2
  obtain ⟨v,rs,search,out,keys,sound,_⟩ := drain_runs (s:=⟨a.y,a.active ∪ a.frame⟩)
    a.ts a.inc a.apart a.unique a.args.1 a.args.2
  change v.heap = writeAll (a.active ∪ a.frame) _ _ at out
  rw [writeAll_frame a.away] at out
  let f := writeAll a.frame a.qs rs
  have de : a.active.Disjoint f := by
    intro i m k
    have no : i ∉ a.frame := a.dis i (Finmap.mem_keys.mp (a.saved.keys ▸ Finmap.mem_keys.mpr m))
    suffices ∀ (qs : List Ticket) (rs : List SearchResult) (g : Rows 10),
        i ∉ g → i ∉ touched qs → i ∉ writeAll g qs rs from
      this a.qs rs _ no (fun h => a.away i h m) k
    intro qs
    induction qs with
    | nil => exact fun _ _ ne _ => ne
    | cons x xs ih =>
      rintro (_|⟨r,rs⟩) g ne free
      · exact ne
      apply ih rs
      · intro mem
        exact (Finmap.mem_insert.mp (Finmap.mem_erase.mp mem).2).elim
          (fun e => free (by simp [touched,e])) ne
      exact fun h => free (.tail _ (.tail _ h))
  have df : (a.cells ∪ a.live).Disjoint f := fun i m =>
    de i (Finmap.mem_keys.mp (a.saved.keys.symm ▸ Finmap.mem_keys.mpr m))
  have sep := rows_disjoint_union_right.mpr ⟨a.sep,(rows_disjoint_union_left.mp df).1⟩
  obtain ⟨w,restore,result⟩ := Saved.restore_runs (s:=⟨a.z,v.heap⟩) a.saved out
    a.undo.1 a.undo.2.1 a.undo.2.2 sep a.path a.keys a.nd rfl
  have second := Banks.runs 8 search restore
  have size : (a.active ∪ a.frame).keys.card ≤ a.heap.keys.card := by
    simp only [Plan.heap,Finmap.keys_union,a.saved.keys,le_refl]
  change (Banks.join drain Saved.restore 8).Runs ⟨(Banks.store a.y a.z a.heap).reg,
    a.active ∪ a.frame⟩ _ _ _ at second
  rw [← eq] at second
  have go := Banks.runs (Banks.right Queue.R 16 8) install second
  have sz : v.size ≤ (a.active ∪ a.frame).keys.card := search.output_size
  refine ⟨_,rs,go.mono (by unfold Plan.price;omega) ?_,result,sound,?_⟩
  · change max a.heap.keys.card (max u.size v.size) ≤ _
    rw [Store.size,eq];omega
  change w.heap.keys = _
  rw [result]
  change v.heap.keys = (a.active ∪ a.frame).keys \ _ at keys
  rw [out,Finmap.keys_union,Finmap.keys_union,a.saved.keys] at keys
  have sep₀ := (rows_disjoint_union_left.mp a.dis).1
  ext i
  have eqi := Finset.ext_iff.mp keys i
  simp only [Finmap.keys_union,Finset.mem_union,Finset.mem_sdiff,Finmap.mem_keys] at eqi ⊢
  by_cases m : i ∈ a.cells
  · have no : i ∉ writeAll a.frame a.qs rs := (rows_disjoint_union_left.mp df).1 i m
    simp [a.sep i m,sep₀ i m,no]
  tauto

end Batch

end DCH.Unified.Merger.GuardWindow
