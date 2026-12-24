module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowCursor
import Mathlib.Tactic

/-! Reload the exact stack and derive the number of born points from the post-edit root count. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
open PointerMachine HeapFrame Parametric Outer Catalog Kinetic Epoch.Group Group.Native IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
open IntervalTree.BucketMemory.Native.Historical (Preserves)
open scoped Classical
namespace Marker
variable {g : Point → ℕ} {ps xs ys : List Point} {p q : Point} {c : Config}
  {w frame book next after : Rows 6} {s t : Desk} {piece : Piece} {pieces_ : List Piece}
  {head_ tag : Word} {fb : Fallback} {x : Fin 6 → Word}

open Writer.Window (PatchAt CursorAt)
open Buckets.PairPage (mask)
open JoinDelete (newlyVisible)
open Buckets.Packet (LineStack)
open Kinetic.Tournament
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {D : ℕ → ℕ} {V : Type} {hp : VerticalHeap V D} {j : ℕ}
  {v : Tagged hs hp j} {live : p∈v.data.live} {big : 256≤j}
  {before after_ : List Point} {A : Finset ℕ} {origin : Desk}

open Merger.Physical.SourceSplice (nextAt Links)
variable {m : Rows 6} {loc : Point → ℕ} {H : Rows 9} {mate : ℕ → ℕ}
  {d : JoinDelete.Physical.Directory} {S : Finset Point} {root : Word}
  {cell : Merger.Physical.Cell} {cs : List Merger.Physical.Cell} {is : List ℕ}

variable {db : Slot.Table (epochHeight j)} {ids : List ℕ}
  {z k : Rows 6} {u : Desk}

open SingletonEdit Grove Upward
open Merger.Physical.SourceSplice (Thread)
open Solo (PlacedReport original_node changed after_chain return_card LinkedRoot Unmoved)
variable {nextMate : ℕ → ℕ} {node : ℕ} {K : Rows 9} {b : Rows 6}
  {X : List Merger.Physical.Cell}

variable {evidence : Prop} {ρ : Word}

def readBounds : Note := ops [.read 21 1 5,.read 21 2 18,
  .assignment (.copy 7 17),.assignment (.copy 24 10),.assignment (.copy 23 11),
  .read 34 1 8,.read 34 2 9,.assignment (.arithmetic .sub 18 9 18),.read 34 0 34]
def restore : Code37 := .seq 0 (Solo.restage.code 0) (.seq 0 (saveRanks.code 0)
  (.seq 0 (Blocks.parameters.bank 25) (readBounds.code 0)))

set_option maxRecDepth 5000 in
theorem restore_runs (s : Desk) (big : 256≤j)
    (level : Header.Level (s.reg 5) j) (lay : Layout next w frame s)
    (patch : PatchAt (removedLines v p live) p (rankBudget j) (update v p live) before after_)
    (ends : Bookends c (mask w A) fb s)
    (points : Writer.SourceOn A c w (s.reg 4) (Solo.changed v p big live))
    (record : Writer.Window.Record c (mask w A) (s.reg 34) (priorPtr v p live g book)
      (before.length+after_.length) ((update v p live).retired.flatMap Piece.points)) :
    let z := update v p live
    ∃x,restore.Runs s x (48*(j+1)+40) s.size ∧ x.heap=s.heap ∧
      x.reg 15=s.reg 25 ∧ Shelved s x ∧ x.reg 33=s.reg 33 ∧
      (scene x).reg 8=priorPtr v p live g book ∧
      Writer.PointsOn A c w ((scene x).reg 5) (Solo.changed v p big live) ∧
      Writer.Boundary c (mask w A) fb (x.reg 10) .bottom ∧
      Writer.Boundary c (mask w A) fb (x.reg 11) .top ∧
      x.reg 17=.scalar (rankBudget j) ∧ x.reg 18=.scalar (lineCount z.born) ∧
      LineStack c (mask w A) (x.reg 34) ((z.retired.flatMap Piece.points).map c.tag).reverse := by
  let r := s.put 19 (s.reg 4)
  let a := savedRanks r
  have first : (Solo.restage.code 0).Runs s r 1 s.size :=
    (Solo.restage.sound 0 (show Solo.restage.exec s=some r from rfl)).1
  obtain ⟨b,step_,heap,vals,_⟩ := Blocks.parameters_runs (a.base (R:=12) (K:=25)) level big
  let u : Desk := b.extend (a.extra (R:=12) (K:=25))
  have bank := Blocks.parameters.bank_runs (a.extra (R:=12) (K:=25)) step_
  rw [Store.extend_base] at bank
  obtain ⟨i,row,ptr,rd,data,len⟩ := points
  obtain ⟨k,z,held,hit,prev,count,stack⟩ := record
  have ee : u.heap=s.heap := heap
  have start : u.reg 21=.ptr i := ptr
  have saved : u.reg 34=.ptr k := held
  have root := lay.saved rd
  have view := lay.saved (Buckets.PairPage.mask_keep w A _ _ hit)
  let x := ((((((((u.put 5 (row 1)).put 18 (row 2)).put 17
    (u.reg 7)).put 10 (u.reg 24)).put 11 (u.reg 23)).put 8 (z 1)).put 9 (z 2)).put 18
    (.scalar (lineCount (update v p live).born))).put 34 (z 0)
  rw [after_chain,patch.result,List.length_append,List.length_append] at len
  have ev : readBounds.exec u=some x := by
    simp [readBounds,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,
      ee,start,saved,root,view,x,len,count,lineCount]
  have full := Routine.seq_runs 0 first (Routine.seq_runs 0 (shelved r).1
    (Routine.seq_runs 0 bank (readBounds.sound 0 ev).1))
  have size : u.size≤s.size := step_.output_size
  have cost : Script.cost readBounds=18 := rfl
  refine ⟨x,full.mono (by omega) ?_,ee,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,prev,data,
    ends.bottom,ends.top,vals.ranks,rfl,stack⟩
  change max s.size (max s.size (max s.size u.size))≤_
  omega

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
