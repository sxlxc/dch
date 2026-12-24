module

public import DCH.Hull.ChartGroupWriterBoundary
import Mathlib.Tactic

/-! Construct the exact historical crossing of consecutive upper-chain points in increasing abscissa order. -/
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


def Peek (s t : Work) :=
  t.reg 8=s.reg 8 ∧ t.reg 10=s.reg 10 ∧ t.reg 11=s.reg 11 ∧ t.reg 12=s.reg 12 ∧
    t.reg 13=s.reg 13 ∧ t.reg 14=s.reg 14

def nextCard : Slot.Primary.Text := ops [.read 13 0 9,.read 9 5 9]
def crossing : Program := .seq 0 (nextCard.code 0) (makeKey 3)

theorem crossing_runs (s : Work) (room : Buffer A s m frame) (ptr : s.reg 8=.ptr a)
    (card : Card c (mask m A) a p) (right : PointsOn A c m (s.reg 13) (r::ps)) (lt : p.1<r.1) (fb : Row) :
    ∃t k,crossing.Runs s t 56 (s.size+2) ∧ Buffer A t k frame ∧ Preserves m k ∧
      Boundary c (mask k A) fb (t.reg 7) (edge p r) ∧ Peek s t := by
  obtain ⟨_,_,_,_,b,cur,read_,base,rd,addr,other,_⟩ := right
  let u := s.put 9 (.ptr b)
  have ev : nextCard.exec s=some u := by
    simp [nextCard,ops,Script.exec,Atom.exec,Store.put,u,cur,room.read read_,base,room.read rd,addr]
  let key : Leaf := .crossing ⟨p,r,lt⟩
  have key_eq : edge p r=key := dite_eq_left lt
  obtain ⟨t,k,run,ok,ext,side,keep,back⟩ :=
    makeKey_runs (c:=c) (fb:=fb) (b:=b) (a:=a) u
      ⟨room.heap,room.apart,room.release,room.live⟩ key ptr rfl card.point other.point
  have same (j : Reg) (lo : 8 ≤ j.val) (hi : j.val < 15) (ne : j≠11) := keep j lo hi ne
  rw [key_eq]
  refine ⟨_,_,(Routine.seq_runs 0 (nextCard.sound 0 ev).1 run).mono le_rfl
    (max_le (Nat.le_add_right ..) le_rfl),ok,ext,side,?_,?_,back,?_,?_,?_⟩
  all_goals exact same _ (by decide) (by decide) (by decide)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
