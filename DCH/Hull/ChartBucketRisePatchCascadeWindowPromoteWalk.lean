module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowRemove
import Mathlib.Tactic

/-! Follow the inserted rank's continuation to the final publication and fetch its physical packet stack. -/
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

def loadLast : Note := .seq (ops [.read 0 3 4,.read 0 0 0]) flag
def walkLast : Code37 := .repeatWhile test 0 (loadLast.code 0)

theorem loadLast_runs (ok : Layout book w frame s) (on_ : Guard s)
    {i : ℕ} {v : Fin 6 → Word} (ptr : s.reg 0=.ptr i) (rd : w.lookup i=some v) :
    ∃a,(loadLast.code 0).Runs s a 7 s.size ∧ a.heap=s.heap ∧ saved s a ∧ Guard a ∧
      a.reg 0=v 0 ∧ a.reg 4=v 3 := by
  let a := (s.put 4 (v 3)).put 0 (v 0)
  obtain ⟨ev,hold⟩ := marked_exec a on_.1
  have call : loadLast.exec s=some (marked a) := by
    rw [loadLast,Script.exec]
    suffices (ops [.read 0 3 4,.read 0 0 0]).exec s=some a by rw [this];exact ev
    simp [ops,Script.exec,Atom.exec,Store.put,ptr,ok.saved rd,a]
  refine ⟨marked a,(loadLast.sound 0 call).1,rfl,?_,hold,rfl,rfl⟩
  intro i hi _
  have ne (j : Fin 37) (low : j.val<5) : i≠j := fun e => (Nat.not_lt_of_ge hi) (e.symm ▸ low)
  simp [a,marked,Store.put,Function.update_of_ne (ne 4 (by decide)),
    Function.update_of_ne (ne 0 (by decide)),Function.update_of_ne (ne 2 (by decide))]

theorem walkLast_runs (ok : Layout book w frame s) (on_ : Guard s)
    (read : Preserves rows w)
    (queue : Writer.Ready c rows fb (s.reg 0)
      (prefix_++[.publish owner (buildSymbolic none none pieces_).ret])) :
    ∃t,walkLast.Runs s t (9*prefix_.length+10) s.size ∧ t.heap=s.heap ∧ saved s t ∧
      Input c rows fb c.tag (t.reg 4) (buildSymbolic none none pieces_).ret := by
  induction prefix_ generalizing s with
  | nil =>
    obtain ⟨i,v,ptr,rd,_,⟨_,data⟩,tail⟩ := queue
    have go : test.target s=some true := by rw [on_.2,ptr];rfl
    obtain ⟨a,run,heap,same,hold,more,one⟩ := loadLast_runs ok on_ ptr (read _ _ rd)
    have stop : test.target a=some false := by
      rw [hold.2,more,show v 0=.nil from tail];rfl
    have full := Routine.while_step (reg:=0) go run (Routine.while_done stop)
    have := run.output_size
    refine ⟨a,full.mono le_rfl (by omega),heap,same,?_⟩
    rw [one];exact data
  | cons x xs ih =>
    obtain ⟨i,v,ptr,rd,_,_,tail⟩ := queue
    have go : test.target s=some true := by rw [on_.2,ptr];rfl
    obtain ⟨a,run,heap,same,hold,more,_⟩ := loadLast_runs ok on_ ptr (read _ _ rd)
    obtain ⟨t,loop,done,kept,data⟩ := ih (s:=a) ⟨heap.trans ok.heap,ok.apart,ok.dis⟩ hold
      (by rw [more];exact tail)
    have full := Routine.while_step (reg:=0) go run loop
    have := run.output_size
    exact ⟨_,full.mono (by rw [List.length_cons];omega)
      (by omega),done.trans heap,fun i hi ne => (kept i hi ne).trans (same i hi ne),data⟩

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
