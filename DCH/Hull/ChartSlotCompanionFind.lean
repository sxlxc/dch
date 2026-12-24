module

public import DCH.Hull.ChartSlotCompanionExtend
import Mathlib.Tactic

/-! The fresh tag disambiguates companions from every ordinary row. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

variable {s u : Machine R} {reg : Fin R → Word} {p d : Fin R} {f : Fin 11}

theorem locate (ok : View H reg s z xs) (ptr : reg p=.ptr i) (read : s.heap.lookup i=some r) :
    let u := s.put (temp R) (r 7)
    ((probe p).code (head R)).Runs s u 1 s.size ∧ View H reg u z xs ∧
      (Comparison.equal (temp R) (tag R)).target u=some (decide (r 7=.ptr z)) := by
  have run : (probe p).exec s=some (s.put (temp R) (r 7)) := by
    simp [probe,Script.exec,Atom.exec,ok.ports,ptr,read]
  have frame := ok.work (j:=2) (by decide) (by decide) (by decide) (r 7)
  refine ⟨((probe p).sound (head R) run).1,frame,?_⟩
  simp [Comparison.target,Store.put,show tag R≠temp R by simp [tag,temp,localReg],ok.stamp]

theorem prepare_runs (ok : View H reg s z xs) (ptr : reg p=.ptr i) (rd : H.lookup i=some v) :
    ∃u b ys w,(prepare p).Runs s u 23 (s.size+1) ∧ View H reg u z ys ∧
      Selected u b i z ys v w ∧ ys.length≤xs.length+1 := by
  cases ok.data.at_ _ _ rd with
  | plain row ordinary blank off =>
    obtain ⟨probe_,next,cmp⟩ := locate ok ptr row
    rw [decide_eq_false (show low v 7≠.ptr z from ordinary)] at cmp
    obtain ⟨t,b,run,post,chosen⟩ := extend_runs next ptr rd row blank off
    have path := Routine.seq_runs (head R) probe_
      (Routine.branch_runs (P:=(reuse p).code (head R)) cmp run)
    exact ⟨_,_,_,_,path.mono le_rfl (by simp [Store.size,Store.put]),post,chosen,le_rfl⟩
  | @split b w row other pair =>
    obtain ⟨probe_,next,cmp⟩ := locate ok ptr row
    have eq : mask v z b 7=.ptr z := by simp [mask]
    rw [decide_eq_true eq] at cmp
    let u := s.put (temp R) (mask v z b 7)
    let t := u.put (copyTo R) (.ptr b)
    have address : u.reg (port p)=.ptr i := (next.ports _).trans ptr
    have view : u.heap.lookup i=some (mask v z b) := row
    have exec : (reuse p).exec u=some t := by
      simp [reuse,Script.exec,Atom.exec,address,view,show mask v z b 8=.ptr b by simp [mask],t]
    have call := ((reuse p).sound (head R) exec).1
    have path := Routine.seq_runs (head R) probe_ (Routine.branch_runs (Q:=extend p) cmp call)
    refine ⟨t,b,xs,w,path.mono (by simp [reuse,Script.cost]) (by simp [Store.size,u,Store.put]),
      next.work (j:=3) (by decide) (by decide) (by decide) (.ptr b),
      ⟨Function.update_self ..,row,other,pair⟩,Nat.le_succ _⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
