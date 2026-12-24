module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinWalk
import Mathlib.Tactic

/-! Run two outward walks before updating owner rows. Closed windows leave the cache bank unchanged. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open DisjointCoreCreate.Bridge (Consecutive)
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace OpenPin
open PinUndo PinCourse DisjointCoreBack.Hull GraphRows
open FingerTree24Mut (Step)

variable {x : Data} {h g k u f : Heap} {v : Loc} {vs : List Loc}
  {i : ℕ} {row : Row} {east : Bool} {m : Bank} {a b p : Word}


def capacity : ℕ := 68

def board : Inst := .seq (.clear 0) (.ifEq 2 0 .skip
  (.seq (.copy 3 9) (.seq (.copy 5 1) (.seq (sweep false capacity)
    (.seq (.copy 8 1) (sweep true capacity))))))

theorem board_size : board.cost ≤ 3200 ∧ board.allocs = 0 := by
  obtain ⟨l,n⟩ := sweep_size false capacity
  obtain ⟨r,m⟩ := sweep_size true capacity
  simp only [board,Step.cost,Step.allocs,n,m]
  unfold capacity at *
  omega

def Runs (r : Signals) (h k : Heap) :=
  ∀ {u f}, Split u h f → ∃ t, (board.toRoutine 0).Runs ⟨r,u⟩ t 3200 u.keys.card ∧
    Split t.heap k f

theorem sound {t : Bank} (e : board.exec m = some t) :
    (board.toRoutine 0).Runs m t 3200 m.size := by
  have run := (Step.sound _ 0 e).1
  rw [board_size.2,Nat.add_zero] at run
  exact run.mono board_size.1 le_rfl

theorem inactive {r : Signals} (idle : r 2 = .nil) (h : Heap) : Runs r h h := by
  intro u f sp
  let m : Bank := ⟨r,u⟩
  refine ⟨m.put 0 .nil,sound ?_,sp⟩
  simp [board,Step.exec,Store.put,idle,m]

def after (vs : List Loc) (a b : Word) (h : Heap) :=
  applyAll (vs.take capacity) a b h

variable {r : Signals} {ws : List Loc}

theorem active (flag : r 2 ≠ .nil)
    (west : Route x h false vs) (east : Route x h true ws)
    (w : r 5 = Ends.first vs) (e : r 8 = Ends.first ws) :
    Runs r h (after ws (r 6) (r 7) (after vs (r 3) (r 4) h)) := by
  intro u f sp
  let m : Bank := ⟨r,u⟩
  let z := m.put 0 .nil
  let a₀ := z.put 9 (r 3)
  let a := a₀.put 1 (r 5)
  have sp' : Split a.heap h f := sp
  obtain ⟨t,l,sep,held⟩ := sweep_exec capacity west sp'
    (by simp [a,a₀,z,Store.put]) (by simp [a,Store.put,w]) (a:=r 3) (b:=r 4)
    (by simp [first,a,a₀,Store.put]) (by simp [second,a,a₀,z,m,Store.put])
  have zt : t.reg 0 = .nil := (held 0 (by decide)).trans (by simp [a,a₀,z,Store.put])
  have next_ : t.reg 8 = Ends.first ws :=
    (held 8 (by decide)).trans (by simp [a,a₀,z,m,Store.put,e])
  have eh := east.later (pins (a:=r 3) (b:=r 4) west capacity)
  let d := t.put 1 (t.reg 8)
  have sp'' : Split d.heap (after vs (r 3) (r 4) h) f := sep
  have aa : d.reg (first true) = r 6 := by
    simp [first,d,Store.put,held 6 (by decide),a,a₀,z,m]
  have bb : d.reg (second true) = r 7 := by
    simp [second,d,Store.put,held 7 (by decide),a,a₀,z,m]
  obtain ⟨out,run,last,_⟩ := sweep_exec capacity eh sp'' (by simp [d,Store.put,zt])
    (by simp [d,Store.put,next_]) aa bb
  refine ⟨out,sound (m:=m) ?_,last⟩
  have zero : (Step.clear 0 : Inst).exec m = some z := rfl
  have test : z.reg 2 ≠ z.reg 0 := by simp [z,m,Store.put,flag]
  have one : (Step.copy 3 9 : Inst).exec z = some a₀ := rfl
  have two : (Step.copy 5 1 : Inst).exec a₀ = some a := rfl
  have three : (Step.copy 8 1 : Inst).exec t = some d := rfl
  rw [board,Step.exec,zero,Option.bind_some,Step.exec,ite_eq_right test,Step.exec,one,
    Option.bind_some,Step.exec,two,Option.bind_some,Step.exec,l,Option.bind_some,Step.exec,
    three,Option.bind_some,run]

end OpenPin
end DCH.Unified.Merger.PhysMergerFinal.Finish
