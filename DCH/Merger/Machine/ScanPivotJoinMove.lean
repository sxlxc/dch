module

public import DCH.Merger.Machine.ScanPivotJoinCache
import Mathlib.Tactic

/-! Tail-recursive positioning of the retained probe pairs. The counter for the midpoint is advanced once per two decrements and kept alongside its pointer. Resumption uses the stored counter directly. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Driver
open ProbeTree ProbeTree.Replay Cslib.Algorithms.Lean

def seek (f : Ptr → Ptr) (x : Ptr) : ℕ → TimeM ℕ Ptr
  | 0 => do TimeM.tick 2; return x
  | n+1 => do TimeM.tick 8; seek f (f x) n

def centre (f : Ptr → Ptr) (x : Ptr) (i : ℕ) : ℕ → TimeM ℕ (Ptr × ℕ)
  | 0 | 1 => do TimeM.tick 3; return (x,i)
  | n+2 => do TimeM.tick 10; centre f (f x) (i+1) n

theorem seek_eq (f : Ptr → Ptr) (x : Ptr) (n : ℕ) :
    (seek f x n).ret=shift f x n ∧ (seek f x n).time=8*n+2 := by
  induction n generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [seek,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,shift,(ih _).1,(ih _).2]
    exact ⟨trivial,by omega⟩

theorem centre_eq (f : Ptr → Ptr) (x : Ptr) (i n : ℕ) :
    (centre f x i n).ret=(ProbeTree.Junction.middle f x n,i+n/2) ∧
      (centre f x i n).time=10*(n/2)+3 := by
  match n with
  | 0 | 1 => exact ⟨rfl,rfl⟩
  | n+2 =>
    obtain ⟨eq,fee⟩ := centre_eq f (f x) (i+1) n
    simp only [centre,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,
      ProbeTree.Junction.middle,eq,fee,Prod.mk.injEq]
    exact ⟨⟨trivial,by omega⟩,by omega⟩

structure State where
  cursor : Cursor
  ports : Tips Ptr
  index : ℕ

def packed (c : Cursor) (p : Tips Ptr) : State :=
  ⟨c,p,match c with
    | .grow .. => 0
    | .narrow l r => l+(r-l)/2⟩

def prepare (t : Tape Ptr) (x y : Ptr) (c : Cursor) : TimeM ℕ State := do
  TimeM.tick 24
  match c with
  | .grow l r z =>
    let u ← seek t.next x (up l r z-l)
    let v ← seek t.prev y (r-down l r z)
    return ⟨c,⟨x,y,u,v⟩,0⟩
  | .narrow l r =>
    let m ← centre t.next x l (r-l)
    return ⟨c,⟨x,y,m.1,m.1⟩,m.2⟩

theorem prepare_eq (t : Tape Ptr) (x y : Ptr) (c : Cursor) :
    (prepare t x y c).ret=packed c (configure t x y c).1 ∧
      (prepare t x y c).time≤32*(configure t x y c).2 := by
  cases c <;> simp only [prepare,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,TimeM.ret_pure,
    TimeM.time_pure,configure,packed,(seek_eq ..).1,(seek_eq ..).2,(centre_eq ..).1,(centre_eq ..).2]
  all_goals exact ⟨trivial,by omega⟩

end Driver

end DCH.Merger.Physical.PaperReplace.Direct.Junction
