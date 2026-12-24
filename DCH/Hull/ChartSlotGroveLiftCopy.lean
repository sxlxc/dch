module

public import DCH.Hull.ChartSlotGroveLiftLocators
import Mathlib.Tactic

/-! Return a separately owned list of point locators, keeping both ends of the half-open report interval and the original node address. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

open JoinDelete (inputsAt)
variable {e : Destination hs ranks d p K} {next : ℕ → ℕ}

open SingletonEdit.Join (potential)


open Merger.Physical.SourceSplice (firstWord headAddr ptr)
open JoinDelete.Physical
variable {v : Layer hs ranks d p H} {src dst : ExtractorMove.Mem} {back : Word}

namespace Upward
open PointerMachine.RecordFields
open JoinDelete.ReplyPath (Pending volume remaining balance credit reply)
variable {bad : List Point} {work : ℕ} {mid : ExtractorMove.Mem} {xs : List (Finset Point)}

def save : Script 16 9 :=
  ops [.assignment (.copy 0 13),.assignment (.copy 1 14),.assignment (.copy 4 15)]

def collect : Script 16 9 :=
  ops [.assignment (.copy 0 2),.assignment (.copy 13 0),.assignment (.copy 14 1),
    .assignment (.copy 15 4),.assignment (.copy 12 8)]

def publish : Routine 16 9 :=
  .seq 0 (save.code 0) (.seq 0 ReplyCopy.program (collect.code 0))

theorem publish_growing : Growing publish := by
  have make : Growing ReplyCopy.program :=
    (script_effect true _ _).seq (Lift.checked_packet.bank 6) _
  exact (script_effect true _ _).seq (make.seq (script_effect true _ _) _) _

theorem publish_runs (win : Window d p S node src) :
    ∃dst,publish.Runs src dst (8*(packet S p).length+35) (src.size+(packet S p).length) ∧
      PacketCopy.FreshPacket d src.heap dst.heap (packet S p) (dst.reg 2) ∧
      Extends src.heap dst.heap ∧
      dst.reg 0=src.reg 0 ∧ dst.reg 1=src.reg 1 ∧ dst.reg 4=src.reg 4 ∧ dst.reg 8=src.reg 8 := by
  obtain ⟨pre,ys,post,thread,pts,bases,lo,hi⟩ := win.rows
  let a := ((src.put 13 (src.reg 0)).put 14 (src.reg 1)).put 15 (src.reg 4)
  have save_ : save.exec src=some a := rfl
  obtain ⟨b,run,copy,_,more,zero,same⟩ :=
    ReplyCopy.program_runs a thread lo hi win.header bases
  let c := (((b.put 2 (b.reg 0)).put 0 (b.reg 13)).put 1 (b.reg 14)).put 4 (b.reg 15)
  let z := c.put 8 (b.reg 12)
  have collect_ : collect.exec b=some z := rfl
  have len : ys.length=(packet S p).length := by rw [←pts,List.length_map]
  rw [pts] at copy
  rw [len] at run
  have cap := run.output_size
  have size : a.size=src.size := rfl
  have walk := Routine.seq_runs 0 (save.sound 0 save_).1
    (Routine.seq_runs 0 run (collect.sound 0 collect_).1)
  have first : save.cost=6 := rfl
  have last : collect.cost=10 := rfl
  exact ⟨z,walk.mono (by omega) (by omega),copy,more,
    same 13 (by decide),same 14 (by decide),same 15 (by decide),zero⟩

theorem carry_window (win : Window d p S node src)
    (more : Extends src.heap dst.heap)
    (lo : dst.reg 0=src.reg 0) (hi : dst.reg 1=src.reg 1)
    (root : dst.reg 4=src.reg 4) : Window d p S node dst := by
  obtain ⟨a,b,c,cnt,hull,pts,l,r⟩ := win.stored
  have thread := cnt.chain.extend more
  exact ⟨root.trans win.header,a,b,c,⟨thread,Merger.Physical.SourceSplice.Extends.read more cnt.count⟩,
    ⟨thread.cells,hull.points,hull.handles⟩,pts,lo.trans l,hi.trans r⟩

end Upward

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
