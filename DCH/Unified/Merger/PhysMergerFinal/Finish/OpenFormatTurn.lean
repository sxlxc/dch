module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenFormatFacts
import Mathlib.Tactic

/-! Install both orders of a normalized wing stack in place. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open TwoPhaseEngine Fusion MergerBands
open Refine (StackRows stackHead)
open DCH.Unified.JoinDelete
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace WingChain
variable {s t : Small} {f g h : Heap} {z y : SiteData} {p q r : Word}
  {xs ys zs : List SiteData}

open CutList
variable {i j : Fin 10}

def wire : Fin 8 ↪ Fin R_tp where
  toFun i := if i = 3 then DisjointCoreTwoPhase.slot (DisjointCoreTwoPhase.arg 9) else DisjointCoreTwoPhase.port (Fin.castLE (by decide : 8 ≤ 32) (Equiv.swap 0 1 i))
  inj' := by
    intro k l eq
    dsimp only at eq
    split_ifs at eq with a b c
    · exact a.trans b.symm
    · exact (DisjointCoreTwoPhase.apart _ _ eq).elim
    · exact (Fusion.separate _ _ eq).elim
    · apply (Equiv.swap (0 : Fin 8) 1).injective
      exact Fin.ext (congrArg (@Fin.val R_tp) eq)

theorem wire_far (k) : wire k ≠ DisjointCoreTwoPhase.slot (DisjointCoreTwoPhase.arg 3) := by
  simp only [wire,Function.Embedding.coeFn_mk]
  split
  · exact slots_ne (by decide)
  exact Fusion.separate _ _

def turn : DisjointCoreTwoPhase.Machine :=
  .seq (DisjointCoreTwoPhase.port 27) (rCopy (DisjointCoreTwoPhase.slot (DisjointCoreTwoPhase.arg 3)) (DisjointCoreTwoPhase.port 1)) (RegisterMap.program swivel wire)

theorem headers (zs : List SiteData) :
    (zs.map SiteData.addr).Sublist (zs.flatMap SiteData.ids) := by
  induction zs with
  | nil => exact .slnil
  | cons z zs ih =>
    rw [List.map_cons,List.flatMap_cons]
    exact (List.Sublist.cons_cons _ (ih.trans (List.sublist_append_right _ _)) :
      (z.addr :: _).Sublist (z.addr :: (z.ids.tail ++ _)))

theorem perm (zs : List SiteData) :
    (zs.reverse.flatMap SiteData.ids).Perm (zs.flatMap SiteData.ids) :=
  (List.reverse_perm _).flatMap_right _

structure Stored (h : Heap) (zs : List SiteData) : Prop where
  sites : ∀ z ∈ zs, LinkedSite h z
  edited : Chain h 0 1 zs
  spine : Chain h 7 8 zs


variable {v : DisjointCoreTwoPhase.State}

theorem turn_runs
    (head : DisjointCoreTwoPhase.saved v (DisjointCoreTwoPhase.arg 3) = hd zs.reverse)
    (zero : v.reg (DisjointCoreTwoPhase.port 0) = .nil) (nil_ : DisjointCoreTwoPhase.saved v (DisjointCoreTwoPhase.arg 9) = .nil)
    (reg : Region v.heap f (zs.flatMap SiteData.ids))
    (stack : StackRows v.heap zs.reverse) (clean : ∀ z ∈ zs, Clean v.heap z) :
    ∃ u, turn.Runs v u (15*zs.length+3) v.size ∧
      Region u.heap f (zs.flatMap SiteData.ids) ∧ Stored u.heap zs ∧
      u.reg (DisjointCoreTwoPhase.port 0) = beginAt zs ∧ DisjointCoreTwoPhase.saved u (DisjointCoreTwoPhase.arg 3) = endAt zs := by
  let a := v.put (DisjointCoreTwoPhase.port 1) (v.reg (DisjointCoreTwoPhase.slot (DisjointCoreTwoPhase.arg 3)))
  let b := RegisterMap.gather wire a
  have h0 : b.reg 0 = hd zs.reverse := by
    change a.reg (DisjointCoreTwoPhase.port 1) = _
    simp [a,Store.put]
    exact head
  have h1 : b.reg 1 = .nil := by
    change a.reg (DisjointCoreTwoPhase.port 0) = _
    simpa +decide [a,Store.put] using zero
  have h3 : b.reg 3 = .nil := by
    change a.reg (DisjointCoreTwoPhase.slot (DisjointCoreTwoPhase.arg 9)) = _
    simpa [reg_saved,a,Store.put,DisjointCoreTwoPhase.apart] using nil_
  obtain ⟨t,go,keys,away,out,top⟩ :=
    swivel_runs h0 h3 stack ((headers _).nodup (reg.perm (perm _).symm).unique)
  rw [h1] at out top
  let u := RegisterMap.store wire a.reg t
  have embed := RegisterMap.runs _ wire a.reg go
  unfold b at embed
  rw [RegisterMap.store_gather] at embed

  have fixed (i) (off : i ∉ zs.map SiteData.addr) : u.heap.lookup i = v.heap.lookup i :=
    away i (by simpa using off)
  have frame : Region u.heap f (zs.flatMap SiteData.ids) :=
    reg.update keys (fun i m => fixed _ (fun n => reg.free _ ((headers zs).subset n) m))
  obtain ⟨left,right⟩ := flipped.links out
  refine ⟨u,(Routine.seq_runs (DisjointCoreTwoPhase.port 27) (rCopy_runs v (DisjointCoreTwoPhase.slot (DisjointCoreTwoPhase.arg 3)) (DisjointCoreTwoPhase.port 1)) embed).mono ?_ ?_,
    frame,⟨fun z m => linked (clean z m) m reg.unique out fixed,left,right⟩,?_,?_⟩
  · simp; omega
  · exact max_le le_rfl le_rfl
  · refine (RegisterMap.inside wire a.reg t.reg 1).trans (top.trans ?_)
    rw [←end_rev zs]
    unfold endAt
    cases zs.reverse.getLast? <;> rfl
  rw [reg_saved]
  refine (RegisterMap.outside wire a.reg t.reg wire_far).trans ?_
  rw [←begin_rev zs,←hd_eq]
  simpa [reg_saved,a,Store.put,DisjointCoreTwoPhase.apart] using head

end WingChain
end DCH.Unified.Merger.PhysMergerFinal.Finish
