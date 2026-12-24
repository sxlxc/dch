module

public import DCH.Hull.ChartGroupNativeOnHeap
import Mathlib.Tactic

/-! Save the old rank and incoming root. Each promotion adds a
descriptor with the old rank, first slot, incoming and returned roots. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

variable {m k : Rows 6} {e : RecordFields.Extra 3}
  {s : Group.Mem} {p : Slot.Payload}

open Kinetic.Tournament
variable {h j : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}

open Arena (front)
variable {js : List ℕ} {events : List (Outer.Birth rep)} {stop_ history : Word}

abbrev Controller := Routine (20+4) 9
abbrev Registers := PointerMachine.Store (20+4) 9
abbrev Fragment := Script (20+4) 9

def active : Comparison (20+4) := .equal 9 11
def more : Fragment := .branch (.equal 12 20) (assign (.constant 1 9)) (assign (.clear 9))
def checkRank : Fragment := .seq (assign (.clear 11)) more
def remember : Fragment := ops [.assignment (.copy 12 21),.assignment (.copy 4 22)]
def addEntry : Controller := Arena.blankPtr (R:=20) (F:=7) 7
def record : Fragment := .seq (ops [
    .write 7 0 23,.write 7 1 21,.write 7 2 22,.write 7 3 13,
    .read 21 0 0,.write 7 4 0,.assignment (.copy 7 23),
    .read 21 3 12,.assignment (.copy 13 4),.assignment (.clear 5),.assignment (.clear 6)])
    checkRank
def promote : Controller := .seq 11 (remember.code 11)
  (.seq 11 (build.bank 4) (.seq 11 addEntry (record.code 11)))
def cascade : Controller := .repeatWhile active 11 promote

structure At (s : Registers) (ids : List ℕ) (limit : Word) : Prop where
  next : s.reg 12=front ids .nil
  end_ : s.reg 20=limit
  zero : s.reg 11=.nil
  flag : s.reg 9=Slot.Batch.bit (front ids .nil) limit

variable {s : Registers}

theorem At.guard_ (ok : At s ids stop_) :
    active.target s=some (decide (front ids .nil≠stop_)) := by
  by_cases eq : front ids .nil=stop_ <;>
    simp [active,Comparison.target,ok.flag,ok.zero,Slot.Batch.bit,eq]

def marked (s : Registers) :=
  (s.put 11 .nil).put 9 (Slot.Batch.bit (s.reg 12) (s.reg 20))

theorem mark_ok (s : Registers) : checkRank.exec s=some (marked s) := by
  by_cases eq : s.reg 12=s.reg 20 <;>
    simp [checkRank,more,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,
      Store.put,Slot.Batch.bit,marked,eq]

def rememberState (s : Registers) := (s.put 21 (s.reg 12)).put 22 (s.reg 4)

theorem remember_runs (s : Registers) :
    (remember.code 11).Runs s (rememberState s) 4 s.size := by
  have ev : remember.exec s=some (rememberState s) := by
    simp [remember,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,rememberState]
  exact (remember.sound 11 ev).1

def entry (prev hdr src dest first : Word) : Fin 9 → Word :=
  ![prev,hdr,src,dest,first,.nil,.nil,.nil,.nil]

def fresh (s : Registers) := s.heap.keys.sup Nat.succ

def extended (s : Registers) : Registers :=
  ⟨(s.put 7 (.ptr (fresh s))).reg,s.heap.insert (fresh s) (fun _ => .nil)⟩

theorem addEntry_runs (s : Registers) :
    addEntry.Runs s (extended s) 1 (s.size+1) ∧ fresh s∉s.heap :=
  ⟨Arena.blankPtr_runs s 7,fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) hi)⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
