module

public import DCH.Hull.ChartSlotEraseGuard
import Mathlib.Tactic

/-! Erase descriptors in the same queue and six-field arena as publications. The dispatcher receives the registered line address as its first argument. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

open IntervalTree
open BucketMemory.Native.Historical (Preserves)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
abbrev Fallback := Sentinels.Symbolic.RecordKeys.Row
variable {c : Config} {p : Point} {v : Tagged hs hp j} {k : Rows 6}
  {fb : Fallback} {cmd : SCall} {queue : List SCall} {u : Word} {row : Slot.Row}

def CommandArgs (c : Config) (w : Rows 6) (fb : Fallback) (row : Slot.Row) :
    SCall → Prop
  | .erase i => row 1=.scalar 1 ∧ row 2=.ptr (c.registry.nodes.address (.line i)) ∧
      row 3=.nil ∧ c.line i
  | .publish xs ys => row 1=.nil ∧ Writer.Presents c w fb (row 2) (row 3) (.publish xs ys)

def ReadyQueue (c : Config) (w : Rows 6) (fb : Fallback) : Word → List SCall → Prop
  | x,[] => x=.nil
  | x,item::xs => ∃i row,x=.ptr i ∧ w.lookup i=some row ∧
      CommandArgs c w fb row item ∧ ReadyQueue c w fb (row 0) xs

theorem ReadyQueue.of_ready (ok : Writer.Ready c w fb u queue) : ReadyQueue c w fb u queue := by
  induction queue generalizing u with
  | nil => exact ok
  | cons cmd queue ih =>
    obtain ⟨i,row,ptr,rd,kind,ready,tail⟩ := ok
    refine ⟨i,row,ptr,rd,?_,ih tail⟩
    cases cmd with
    | erase => exact False.elim ready
    | publish => exact ⟨kind,ready⟩

theorem ReadyQueue.more (ok : ReadyQueue c w fb u queue) (ext : Preserves w k) :
    ReadyQueue c k fb u queue := by
  induction queue generalizing u with
  | nil => exact ok
  | cons cmd queue ih =>
    obtain ⟨i,row,ptr,rd,ready,tail⟩ := ok
    refine ⟨i,row,ptr,ext _ _ rd,?_,ih tail⟩
    cases cmd with
    | erase => exact ready
    | publish => exact ⟨ready.1,ready.2.more ext⟩

def retireArgs : Note := ops [.assignment (.clear 0),.assignment (.constant 1 1),
  .assignment (.copy 33 2),.assignment (.clear 3),.assignment (.copy 25 15)]
def retireCursor : Note := ops [.assignment (.copy 7 19),.assignment (.copy 15 25)]
def retireTicket : Code37 := .seq 0 (retireArgs.code 0)
  (.seq 0 (Writer.push.bank 21) (retireCursor.code 0))

def retireInput (s : Desk) : Desk :=
  (((((s.put 0 .nil).put 1 (.scalar 1)).put 2 (s.reg 33)).put 3 .nil).put 15 (s.reg 25))
def retireOutput (s : Desk) := (s.put 19 (s.reg 7)).put 25 (s.reg 15)

set_option maxRecDepth 4096 in
theorem retireTicket_runs (s : Desk) (c : Config) (fb : Fallback) (p : Point)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame) (rel : Release w (s.reg 25))
    (arg : s.reg 33=incidence c p) (active : c.line (c.tag p)) :
    ∃t k,retireTicket.Runs s t 33 (s.size+1) ∧ t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      Preserves w k ∧ Release k (t.reg 25) ∧
      handles (ports t)=Function.update (handles (ports s)) 5 (t.reg 25) ∧
      t.reg 35=s.reg 35 ∧ t.reg 36=s.reg 36 ∧
      ReadyQueue c k fb (t.reg 19) [.erase (c.tag p)] := by
  let a := retireInput s
  have ev : retireArgs.exec s=some a := rfl
  obtain ⟨x,k,i,row,run,space,ext,ptr,rd,parts,keep⟩ :=
    Writer.push_runs (a.base (R:=16) (K:=21)) (m:=w) (frame:=frame) ⟨eq,dis,rel⟩
  let u : Desk := x.extend (a.extra (R:=16) (K:=21))
  have bank := Writer.push.bank_runs (a.extra (R:=16) (K:=21)) run
  rw [Store.extend_base] at bank
  have out : retireCursor.exec u=some (retireOutput u) := rfl
  have full := Routine.seq_runs 0 (retireArgs.sound 0 ev).1
    (Routine.seq_runs 0 bank (retireCursor.sound 0 out).1)
  refine ⟨retireOutput u,k,full.mono le_rfl ?_,space.heap,space.apart,ext,space.release,
    ?_,rfl,rfl,i,row,ptr,rd,⟨parts 1,?_,parts 3,active⟩,parts 0⟩
  · have sz : u.size≤s.size+1 := run.output_size
    exact max_le (Nat.le_add_right ..) (max_le le_rfl sz)
  · funext j
    fin_cases j
    · exact keep 5 (by decide) (by decide)
    · exact keep 10 (by decide) (by decide)
    · exact keep 12 (by decide) (by decide)
    · exact keep 13 (by decide) (by decide)
    · exact keep 14 (by decide) (by decide)
    · rfl
  · exact (parts 2).trans arg

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
