module

public import DCH.Hull.ChartGroupWriterInbox
import Mathlib.Tactic

/-! Decode and expand a linked command in the common packet arena. Five saved registers suffice for the queue and epoch constants. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
open PointerMachine HeapFrame Parametric Kinetic IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Slot.Primary (Reg Work Program)
open BucketMemory.Native.Historical (Preserves SideAt)
open Sentinels.Symbolic.RecordKeys (Row Key)
open Buckets (Config PairAt)
open scoped Classical

open Buckets.PairPage (mask mask_keep)
variable {A : Finset ℕ}
variable {m k frame z : Rows 6} {s t u : Work} {d : JoinDelete.Physical.Directory}
  {H : Rows 9} {mate : ℕ → ℕ} {i j a b : ℕ} {v : Fin 6 → Word} {c : Config} {fb : Row}
  {p r : Point} {ps xs ys : List Point} {w w' : Word} {ids : List ℕ} {xs' : List ℕ}

open Outer.Catalog (SCall)
variable {ch : Native.Change} {changes : List Native.Change} {calls rest : List SCall}
  {h : ℕ}


abbrev Bank := PointerMachine.Store (21+5) 6
abbrev Program26 := Routine (21+5) 6
abbrev Script26 := Script (21+5) 6

def core (s : Bank) : Work := PointerMachine.Store.base (K:=10) s

structure Context (c : Config) (m : Rows 6) (fb : Row) (h : ℕ) (s : Bank) : Prop where
  top : Boundary c m fb (s.reg 23) .top
  bottom : Boundary c m fb (s.reg 24) .bottom
  unit : s.reg 25=.scalar h

def fetchCommand : Script26 := ops [.assignment (.copy 23 9),.assignment (.copy 24 10),
  .assignment (.copy 25 17),.read 21 2 5,.read 21 3 8,.read 21 0 21]
def readCommand : Program26 := .seq 0 (fetchCommand.code 0) (materialize.bank 5)

theorem readCommand_runs (s : Bank) (room : Buffer A (core s) m frame)
    (ctx : Context c (mask m A) fb h s) (pos : 0<h)
    (src : InboxOn A c m (s.reg 21) (ch::changes)) :
    ∃t k,readCommand.Runs s t (35*ch.1.length+189*ch.2.length+49)
        (s.size+ch.1.length+5*ch.2.length) ∧
      Buffer A (core t) k frame ∧ Preserves m k ∧ Context c (mask k A) fb h t ∧
      InboxOn A c k (t.reg 21) changes ∧ t.reg 22=s.reg 22 ∧
      Presents c (mask k A) fb (t.reg 20) (t.reg 16) (Native.asCall h c.tag ch) := by
  obtain ⟨i,row,ptr,rd,lt,old,cur,tail⟩ := src
  let u := (((((s.put 9 (s.reg 23)).put 10 (s.reg 24)).put 17 (s.reg 25)).put
    5 (row 2)).put 8 (row 3)).put 21 (row 0)
  have hit : s.heap.lookup i=some row := room.read rd
  have ev : fetchCommand.exec s=some u := by
    simp [fetchCommand,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,ptr,hit,u]
  have inputs : Args A c m fb ch.1 ch.2 h u.base :=
    ⟨old,cur,ctx.top,ctx.bottom,ctx.unit⟩
  obtain ⟨v,k,main,out,ext,data⟩ :=
    encoded_runs u.base ⟨room.heap,room.apart,room.release,room.live⟩ inputs lt pos
  have bank := materialize.bank_runs u.extra main
  rw [Store.extend_base] at bank
  have full := Routine.seq_runs 0 (fetchCommand.sound 0 ev).1 bank
  exact ⟨v.extend u.extra,k,full.mono (by rw [show fetchCommand.cost=12 from rfl];omega)
    (max_le (by omega) le_rfl),⟨out.heap,out.apart,out.release,out.live⟩,ext,
    ⟨ctx.top.kept ext,ctx.bottom.kept ext,ctx.unit⟩,tail.more ext,rfl,data⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
