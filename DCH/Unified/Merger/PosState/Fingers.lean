module

public import DCH.Unified.Merger.PosState.Climb
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

namespace Trees
open FingerTree24Mut (Item)
open DirectLinks.Start (Run run_of_tree)
open Splitter (OpenShape firstPtr lastPtr)

def findLast : Code := repeatWhileNeq 16 8 8
  ((Step.seq (.copy 16 15) (.read 15 1 16)).toRoutine 8)

variable {s : State} {w : Word} {items : List Item} {h : Rows 10} {p : ℕ}

theorem last_runs (path : Run s.heap 1 .nil (items.map Item.addr))
    (cur : s.reg 16 = firstPtr items) (nil : s.reg 8 = .nil) (empty : items = [] → s.reg 15 = .nil) :
    ∃ t, findLast.Runs s t (5*items.length+1) s.size ∧ t.heap = s.heap ∧
      t.reg 15 = lastPtr items ∧ ∀ j : Fin regs, j ≠ 15 → j ≠ 16 → t.reg j = s.reg j := by
  induction items generalizing s with
  | nil => exact ⟨s,whileNeq_done (cur.trans nil.symm),rfl,empty rfl,fun _ _ _ => rfl⟩
  | cons a xs ih =>
    obtain ⟨⟨r,l,next⟩,tl⟩ := path
    change s.reg 16 = .ptr a.addr at cur
    have n : r 1 = firstPtr xs := next.trans (by cases xs <;> rfl)
    let u := (s.put 15 (.ptr a.addr)).put 16 (firstPtr xs)
    have go : ((Step.seq (.copy 16 15) (.read 15 1 16)).toRoutine 8).Runs s u 3 s.size :=
      (Step.sound _ _ (by simp +decide [Step.exec,u,Store.put,cur,l,n])).1
    have ne : s.reg 16 ≠ s.reg 8 := by simp [cur,nil]
    have z : u.reg 8 = .nil := by simp +decide [u,Store.put,nil]
    cases xs with
    | nil =>
      have end' : findLast.Runs u u 1 u.size := whileNeq_done (show u.reg 16 = u.reg 8 from z.symm)
      exact ⟨u,(whileNeq_step ne go end').mono (by simp) (by have := go.output_size;omega),
        rfl,by simp +decide [u,Store.put,lastPtr,FingerTree24Mut.optPtr],
        fun j x y => by simp [u,Store.put,x,y]⟩
    | cons b bs =>
      obtain ⟨t,run,ht,r15,keep⟩ := ih (s:=u) tl rfl z (by simp)
      exact ⟨t,(whileNeq_step ne go run).mono (by simp only [List.length_cons];omega)
        (by have := go.output_size;omega),ht,r15,fun j x y =>
          (keep j x y).trans (by simp [u,Store.put,x,y])⟩

theorem root_runs (sh : OpenShape w items p h) (inc : Seed.Contains h s.heap)
    (ne : items ≠ []) (cur : s.reg 13 = firstPtr items) (nil : s.reg 12 = .nil) :
    ∃ t, climb.Runs s t (10*items.length+1) s.size ∧ Kept s t ∧ t.reg 13 = w := by
  cases sh with
  | empty => contradiction
  | @live r _ _ _ model =>
    obtain _|⟨a,xs⟩ := items
    · contradiction
    obtain ⟨ls,rest,eq,keys,levels⟩ := model.toLevelsReclaimable (leftEnd:=a.addr) rfl
    obtain _|⟨l,ls⟩ := ls
    · contradiction
    obtain rfl := Option.some.inj eq
    have bound := model.card_le
    rw [keys,List.toFinset_card_of_nodup levels.1] at bound
    have self : Parent h r r := by
      obtain ⟨_,t,rfl,_,_,_,_,stored,_⟩ := model
      exact top t stored
    obtain ⟨t,run,k,ptr⟩ := climb_runs levels self inc cur (by rw [cur,nil];exact Word.noConfusion)
    exact ⟨t,run.mono (by omega) le_rfl,k,ptr⟩

end Trees

end DCH.Unified.Merger.PosState
