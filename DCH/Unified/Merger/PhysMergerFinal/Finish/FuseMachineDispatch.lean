module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachineSecond
import Mathlib.Tactic

/-! Skip the optional cross-site job at equality boundaries and at the end sentinel. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open SpineCore (spine)
variable {s0 s1 : Board} {job : Job} {z y : SiteData} {stop next : Word}
  {pre_ post_ zs : List SiteData} {old src dst : Data} {P : Data → Heap → Prop}
  {js : List Job} {ticks : ℕ}

theorem finishCell_runs (a : Access I root P src)
    (ready : Executing I P old src x h (extra z zs ++ js)) (mask : Compressed x h s0.heap)
    (seq : spine src = pre_ ++ (z::zs) ++ post_)
    (out : ∀ q ∈ zs, .ptr q.addr ≠ sentinel post_)
    (hdr : RowState z (sentinel post_) (cursor (sentinel post_) zs) s0)
    (tag : s0.reg (low 2) = .ptr root) :
    ∃ s1 dst g ticks, finishCell.Runs s0 s1 (rate * ticks+14) (s0.size+3) ∧
      Actions I root (extra z zs) x h dst g ticks ∧ Compressed dst g s1.heap ∧
      RowState z (sentinel post_) (cursor (sentinel post_) zs) s1 ∧ s1.reg (low 2) = .ptr root := by
  let idle := Routine.skip width 10
  let check := ifEq (high 5) (high 7) second idle
  have skip := Routine.skip_runs s0
  cases zs with
  | nil =>
    have yes : s0.reg (high 2) = s0.reg (high 1) := hdr.next_.trans hdr.until_.symm
    have one := ifEq_true (Q:=check) yes skip
    exact ⟨_,_,_,0,one.mono (by omega) (by omega),.nil,mask,hdr,tag⟩
  | cons y ys =>
    have no : s0.reg (high 2) ≠ s0.reg (high 1) := by
      rw [hdr.next_,hdr.until_];exact out y List.mem_cons_self
    have same : s0.reg (high 5) = s0.reg (high 7) ↔ z.hi.kind = .established := by
      rw [hdr.kind,hdr.two]
      cases z.hi.kind <;> norm_num [Kind.code]

    by_cases est : z.hi.kind = .established
    · simp only [extra,ite_eq_left est,List.singleton_append] at ready ⊢
      obtain ⟨s1,dst,g,n,run,step,packed,state,key⟩ := second_runs a ready mask seq hdr tag
      have two := ifEq_false (P:=idle) no (ifEq_true (Q:=idle) (same.mpr est) run)
      refine ⟨_,_,_,n,two.mono (by omega) (by omega),?_,packed,state,key⟩
      simpa using Actions.cons step (.nil (I:=I) (root:=root))
    simp only [extra,ite_eq_right est]
    have two := ifEq_false (P:=idle) no (ifEq_false (P:=second) (mt same.mp est) skip)
    exact ⟨_,_,_,0,two.mono (by omega) (by omega),.nil,mask,hdr,tag⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
