module

public import DCH.Hull.ChartSlotSoloTopKeep
import Mathlib.Tactic

/-! Splice the new active interval and its private source in one program. The exit restores both guards, the parent and its detached occurrence for publication. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

namespace Upper
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}
open Merger.Physical (head)
open Merger.Physical.SourceSplice (HasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
variable {dir l r : ℕ} {pre post xs : List Cell}

open Merger.Physical.SourceSplice (firstWord ptr headAddr)
variable {L R : List Cell} {zs : List Promotion}

def initial (s : Machine) :=
  let a := ((s.put 11 (s.reg 1)).put 12 (s.reg 5)).put 1 (s.reg 0)
  (a.put 0 (s.reg 2)).put 9 (s.reg 3)
def changed (s : Machine) :=
  let a := ((s.put 13 (s.reg 0)).put 14 (s.reg 3)).put 15 (s.reg 9)
  let b := ((a.put 1 (s.reg 11)).put 0 (s.reg 12)).put 12 (s.reg 6)
  b.put 9 (s.reg 10)
def returned (s : Machine) :=
  (((s.put 0 (s.reg 13)).put 1 (s.reg 14)).put 2 (s.reg 12)).put 4 (s.reg 15)

structure PortsOut (s : Machine) (node slot : ℕ) (post : List Cell) (zs : List Promotion) : Prop where
  front : s.reg 0=firstWord (above zs) (headAddr post)
  stop : s.reg 1=ptr (headAddr post)
  old : s.reg 2=.ptr slot
  parent : s.reg 4=.ptr node

theorem applyBoth_runs (src : Layout s.heap node l pre post L R x y zs)
    (made : Prepared H s.heap node dir zs) (opened : Open s x.addr node y.addr dir l)
    (active : s.reg 0=head (above zs)) (source : s.reg 1=head (aside zs)) :
    ∃t J,applyBoth.Runs s t (43*zs.length+127) s.size ∧ PortsOut t node x.addr post zs ∧
      Patch.Installed s.heap J node pre post (above zs) x ∧ Spliced J t.heap l L R (aside zs) y := by
  let a := initial s
  have init : setup.exec s=some a := rfl
  have apart : ((above zs).map Cell.addr).Disjoint (scope node (pre++x::post)) := by
    rw [slots];exact fun _ hi h => src.prior _ (List.mem_append_left _ h) (List.mem_append_left _ hi)
  obtain ⟨u,run,upd,first,stop,old,top⟩ := Patch.program_runs (s:=a.base (K:=6)) src.data.chain
    src.data.count made.upper (prepared_top made) apart opened.pivot active opened.parent
  let b := u.extend (Store.extra (R:=10) (K:=6) a)
  have mid : switch.exec b=some (changed b) := rfl
  have go := Patch.program.bank_runs (Store.extra (R:=10) (K:=6) a) run
  rw [Store.extend_base] at go
  obtain ⟨linked,chain,ready⟩ := src.right made upd
  have fresh : ((aside zs).map Cell.addr).Disjoint (scope l (L++y::R)) := by
    rw [shells];exact fun _ hi h => src.prior _ (List.mem_append_right _ h) (List.mem_append_right _ hi)
  obtain ⟨v,walk,end_⟩ := splice_runs (s:=(changed b).base (K:=6)) linked chain ready fresh
    opened.source source opened.header
  let c := v.extend (Store.extra (R:=10) (K:=6) (changed b))
  have ev : finish.exec c=some (returned c) := rfl
  have call := JoinDelete.Physical.SlotSplice.program.bank_runs (Store.extra (R:=10) (K:=6) (changed b)) walk
  rw [Store.extend_base] at call
  have all_ := Routine.seq_runs 0 (setup.sound 0 init).1 (Routine.seq_runs 0 go
    (Routine.seq_runs 0 (switch.sound 0 mid).1 (Routine.seq_runs 0 call (finish.sound 0 ev).1)))
  have bu : b.size≤s.size := run.output_size
  have cv : c.size≤b.size := walk.output_size
  refine ⟨returned c,u.heap,all_.mono ?_ ?_,⟨first,stop,old,top⟩,upd,end_⟩
  · change 10+1+(24*(above zs).length+52+1+(14+1+(19*(aside zs).length+39+1+8)))≤_
    simp only [above,aside,List.length_map];omega
  · change max s.size (max s.size (max b.size (max b.size c.size)))≤_
    omega

end Upper

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
