module

public import DCH.Hull.ChartGroupWriterView
import Mathlib.Tactic

/-! Attach the two comparison cutoffs and the incidence handle to the next packet row. -/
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


def pack : Slot.Primary.Text := ops [.read 8 3 1,.assignment (.copy 12 0),
  .assignment (.copy 7 2),.assignment (.copy 11 3),.assignment (.copy 7 11)]
def recordArc : Program := .seq 0 (pack.code 0) push

def arc (p : Point) (prev next : Option Point) : Sentinels.Symbolic.Arc :=
  ⟨p,Sentinels.Symbolic.lower p next,Sentinels.Symbolic.upper p prev⟩

theorem pack_runs (s : Work) (room : Buffer A s m frame)
    (ptr : s.reg 8=.ptr a) (card : Card c (mask m A) a p)
    (lo : Boundary c (mask m A) fb (s.reg 7) (Sentinels.Symbolic.lower p ps.head?))
    (hi : Boundary c (mask m A) fb (s.reg 11) (Sentinels.Symbolic.upper p prev))
    (tail : ArcStack c (mask m A) fb c.tag (s.reg 12) arcs) :
    ∃t k,recordArc.Runs s t 28 (s.size+1) ∧ Buffer A t k frame ∧ Preserves m k ∧
      ArcStack c (mask k A) fb c.tag (t.reg 7) (arc p prev ps.head?::arcs) ∧
      t.reg 10=s.reg 10 ∧ t.reg 11=s.reg 7 ∧ t.reg 13=s.reg 13 ∧ t.reg 14=s.reg 14 := by
  obtain ⟨v,rd,_,_,_,address⟩ := card.data
  let u := ((((s.put 1 (v 3)).put 0 (s.reg 12)).put 2 (s.reg 7)).put 3 (s.reg 11)).put 11 (s.reg 7)
  have ev : pack.exec s=some u := by
    simp [pack,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,u,ptr,room.fixed rd]
  obtain ⟨t,k,i,row,run,out,ext,top,hit,part,same⟩ :=
    protected_push u ⟨room.heap,room.apart,room.release,room.live⟩
  obtain ⟨l,left,low⟩ := lo.kept ext
  obtain ⟨r,right,high⟩ := hi.kept ext
  refine ⟨t,k,(Routine.seq_runs 0 (pack.sound 0 ev).1 run).mono le_rfl
    (max_le (Nat.le_add_right ..) le_rfl),out,ext,⟨i,row,top,hit,card.active,?_,?_,?_⟩,
    same 10 (by decide) (by decide),same 11 (by decide) (by decide),
    same 13 (by decide) (by decide),same 14 (by decide) (by decide)⟩
  · exact (part 1).trans address
  · exact ⟨l,r,(part 2).trans left,(part 3).trans right,low,high⟩
  · have link : row 0=s.reg 12 := part 0
    rw [link];exact arcs_more tail ext

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
