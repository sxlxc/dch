module

public import DCH.Unified.Merger.PhysMergerWindow.Publish
public import DCH.Merger.Machine.MixedGuardPair
public import DCH.Merger.MixedSlab
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

open FingerTree.Code.Flow GuardSeek
variable {S V : Finset Point} {G : Finset Shortcut}
local notation "End" => SiteEnd S V G
local notation "RowG" => GuardSeek.Row S V G

def marker (d : Bool) : Fin 10 := if d then 3 else 2
def along (d : Bool) : Fin 10 := if d then 1 else 8

def Thread10 (h : Rows 10) (d : Bool) (loc : End → ℕ) : List RowG → Prop
  | [] => True
  | a::xs => ∃ row, h.lookup a.addr = some row ∧
    row (marker d) = markWord loc a.guard ∧ row (along d) = GuardSeek.head xs ∧
    Thread10 h d loc xs

/-- Register 8 holds nil. A miss takes exactly three instructions. -/
def seek10 (d : Bool) : Routine 16 10 :=
  ⟨5,0,fun i => match i.val with
    | 0 => .read 0 (marker d) 2 1
    | 1 => .equal 2 8 2 3
    | 2 => .read 0 (along d) 0 0
    | 3 => .copy 2 0 4
    | _ => .halt⟩

def Kept (s t : Mem) := t.heap = s.heap ∧
  ∀ i : Fin 16, i ≠ 0 → i ≠ 2 → t.reg i = s.reg i

theorem seek10_runs {s : Mem} {d : Bool} {loc : End → ℕ}
    {xs : List RowG} {r : RowG} {p : End}
    (chain : Thread10 s.heap d loc xs) (arg : s.reg 0 = GuardSeek.head xs)
    (nil : s.reg 8 = .nil) (hit : found xs = some r) (mark : r.guard = some p) :
    ∃ t, (seek10 d).Runs s t (3*(skips xs).length+3) s.size ∧
      Kept s t ∧ t.reg 0 = .ptr (loc p) := by
  induction xs generalizing s with
  | nil => simp [found] at hit
  | cons a xs ih =>
    obtain ⟨v,lk,m,n,tail⟩ := chain
    let b := s.put 2 (v (marker d))
    let P := seek10 d
    have first : P.machine.step (P.state (0 : Fin 5) s) = some (P.state (1 : Fin 5) b) := by
      simp [P,seek10,Routine.machine,Routine.state,PointerMachine.step,arg,GuardSeek.head,lk,b,Store.put]
    have same : b.reg 8 = .nil := by simp +decide [b,Store.put,nil]
    cases e : a.guard with
    | none =>
      have test : P.machine.step (P.state (1 : Fin 5) b) = some (P.state (2 : Fin 5) b) := by
        simp +decide [P,seek10,Routine.machine,Routine.state,PointerMachine.step,b,Store.put,m,e,
          markWord,nil]
      let c := b.put 0 (GuardSeek.head xs)
      have move : P.machine.step (P.state (2 : Fin 5) b) = some (P.state (0 : Fin 5) c) := by
        simp +decide [P,seek10,Routine.machine,Routine.state,PointerMachine.step,c,b,Store.put,
          arg,GuardSeek.head,lk,n]
      obtain ⟨t,⟨last,halt,walk⟩,keep,out⟩ := ih (s:=c) tail (by simp [c,Store.put])
        (by simp +decide [c,Store.put,same]) (by simpa [found,e] using hit)
      refine ⟨t,⟨last,halt,(Trace.step first (.step test (.step move walk))).weaken
        (by simp [skips,e];omega) ?_⟩,⟨keep.1,?_⟩,out⟩
      · simp [Routine.state,b,c,Store.put,Store.size]
      intro i i0 i2
      simp [keep.2 i i0 i2,c,b,Store.put,i0,i2]
    | some q =>
      have ar : a = r := by simpa [found,e] using hit
      have val : v (marker d) = .ptr (loc p) := by rw [m,ar,mark];rfl
      have test : P.machine.step (P.state (1 : Fin 5) b) = some (P.state (3 : Fin 5) b) := by
        simp +decide [P,seek10,Routine.machine,Routine.state,PointerMachine.step,b,Store.put,val,nil]
      let t := b.put 0 (.ptr (loc p))
      have stop : P.machine.step (P.state (3 : Fin 5) b) = some (P.state (4 : Fin 5) t) := by
        simp [P,seek10,Routine.machine,Routine.state,PointerMachine.step,t,b,Store.put,val]
      refine ⟨t,⟨(4 : Fin 5),rfl,(Trace.step first (.step test (.step stop (.refl _)))).weaken
        (by simp [skips,e]) ?_⟩,⟨rfl,?_⟩,by simp [t,Store.put]⟩
      · simp [Routine.state,t,b,Store.put,Store.size]
      intro i i0 i2
      simp [t,b,Store.put,i0,i2]

end DCH.Unified.Merger.GuardWindow
