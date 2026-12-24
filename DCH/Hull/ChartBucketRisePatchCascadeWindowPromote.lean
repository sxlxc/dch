module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowPromoteWalk
import Mathlib.Tactic

/-! Decorate only the final rank after a nonempty sequence of carry publications. -/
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

open ChainTree
variable {r : Route (epochHeight j)} {mid : Rows 6}

open Buckets.Stream (Input)
variable {prefix_ : List SCall} {owner : List ℕ} {rows : Rows 6}
  {room : v.data.count+1≤2^(j+1)} {fresh : p∉v.data.live}

def firstCall : Note := .seq (ops [.assignment (.copy 19 0),.assignment (.clear 3)]) flag
def finalStack : Note := assign (.copy 4 0)
def promote : Code37 := .seq 0 (firstCall.code 0) (.seq 0 walkLast (.seq 0 (finalStack.code 0) decorate))

theorem promote_runs (ok : Layout book w frame s)
    (queue : Writer.Ready c rows fb (s.reg 19)
      (prefix_++[.publish owner (buildSymbolic none none pieces_).ret]))
    (read : Preserves rows w)
    (live : ∀p∈pieces_.flatMap Piece.points,Origin c g frame p ∧ g p∈book)
    (uniq : ((pieces_.flatMap Piece.points).map g).Nodup) :
    ∃t k,promote.Runs s t (9*prefix_.length+35*lineCount pieces_+27) s.size ∧
      Layout k w frame t ∧ Change book k ((pieces_.flatMap Piece.points).map g) ∧
      (∀piece∈pieces_,Labelled g k piece) ∧ saved s t := by
  let a := (s.put 0 (s.reg 19)).put 3 .nil
  obtain ⟨flag_,hold⟩ := marked_exec a rfl
  have ev : firstCall.exec s=some (marked a) := by
    rw [firstCall,Script.exec]
    suffices (ops [.assignment (.copy 19 0),.assignment (.clear 3)]).exec s=some a by
      rw [this];exact flag_
    simp [ops,Script.exec,Atom.exec,Assignment.eval,Store.put,a]
  have first : (firstCall.code 0).Runs s (marked a) 7 s.size := (firstCall.sound 0 ev).1
  obtain ⟨u,walk,heap,same,input⟩ := walkLast_runs (s:=marked a) ⟨ok.heap,ok.apart,ok.dis⟩ hold read queue
  let b := u.put 0 (u.reg 4)
  have last : (finalStack.code 0).Runs u b 1 u.size :=
    (finalStack.sound 0 (show finalStack.exec u=some b from rfl)).1
  obtain ⟨t,k,run,lay,edit,labels,kept⟩ := decorate_runs (s:=b) (book:=book)
    ⟨heap.trans ok.heap,ok.apart,ok.dis⟩ input read live uniq
  have full := Routine.seq_runs 0 first (Routine.seq_runs 0 walk (Routine.seq_runs 0 last run))
  have := first.output_size
  have := walk.output_size
  have eq : (marked a).size=s.size := rfl
  have eq' : b.size=u.size := rfl
  refine ⟨_,_,full.mono (by omega) (by omega),lay,edit,labels,?_⟩
  intro i hi ne
  have off (j : Fin 37) (lo : j.val<5) : i≠j := fun e => (Nat.not_lt_of_ge hi) (e.symm ▸ lo)
  rw [kept i hi ne]
  simp [b,Store.put,Function.update_of_ne (off 0 (by decide)),same i hi ne,a,marked,
    Function.update_of_ne (off 2 (by decide)),Function.update_of_ne (off 3 (by decide))]

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
