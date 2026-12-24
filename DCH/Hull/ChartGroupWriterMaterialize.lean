module

public import DCH.Hull.ChartGroupWriterOpen
import Mathlib.Tactic

/-! One physical report call, from the two register arguments to the exact packet consumed by the resident index. -/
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

open Sentinels.Symbolic (Leaf Arc Report edge upper lower)
open Buckets.Packet (ArcStack)
variable {prev : Option Point} {n : ℕ} {arcs : List Sentinels.Symbolic.Arc}


variable {h : ℕ} {cs : List (List Point)} {rs : List Sentinels.Symbolic.Report}


open Buckets.Packet (LineStack)
open Buckets.Stream (Input)

theorem materialize_runs (s : Host) (room : Buffer A (base s) m frame)
    (args : Args A c m fb ps xs h s) (lt : Increasing xs) (pos : 0<h) :
    ∃t k,materialize.Runs s t (35*ps.length+189*xs.length+36) (s.size+ps.length+5*xs.length) ∧
      Buffer A (base t) k frame ∧ Preserves m k ∧
      LineStack c (mask k A) (t.reg 20) (ps.map c.tag).reverse ∧
      Input c (mask k A) fb c.tag (t.reg 16) (reports h xs) := by
  obtain ⟨u,y,first,mid,ext,opened⟩ := openPacket_runs s room args
  obtain ⟨v,k,second,out,more,data⟩ :=
    born_runs u.base mid opened.src lt pos opened.bottom opened.top opened.unit opened.count
  have bank := born.bank_runs u.extra second
  rw [Store.extend_base] at bank
  have full := Routine.seq_runs 0 first bank
  have cap := first.output_size
  refine ⟨v.extend u.extra,k,full.mono (by omega) ?_,
    ⟨out.heap,out.apart,out.release,out.live⟩,preserve ext more,stack_more opened.retired (restrict A more),data⟩
  change max _ (u.size+_)≤_
  omega

def Presents (c : Config) (m : Rows 6) (fb : Row) (retired born : Word) :
    Outer.Catalog.SCall → Prop
  | .publish old rs =>
    LineStack c m retired old.reverse ∧ Input c m fb c.tag born rs
  | .erase _ => False

theorem encoded_runs (s : Host) (room : Buffer A (base s) m frame)
    (args : Args A c m fb ps xs h s) (lt : Increasing xs) (pos : 0<h) :
    ∃t k,materialize.Runs s t (35*ps.length+189*xs.length+36) (s.size+ps.length+5*xs.length) ∧
      Buffer A (base t) k frame ∧ Preserves m k ∧
      Presents c (mask k A) fb (t.reg 20) (t.reg 16) (Native.asCall h c.tag (ps,xs)) :=
  materialize_runs s room args lt pos

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
