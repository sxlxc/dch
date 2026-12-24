module

public import DCH.Hull.ChartSlotGroveIndexRound
import Mathlib.Tactic

/-! Every original coordinate record can still be dereferenced at its old address after the packed round trip. -/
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

def readable (d : JoinDelete.Physical.Directory) (H : Rows 9) (p : Point) :=
  FingerTree.Code.read H (d.base p) 0=some (.scalar p.1) ∧
  FingerTree.Code.read H (d.base p) 1=some (.scalar p.2)

end Upward

namespace Prepare.Operand.Index
open Upward (readable)
open PointerMachine.RecordFields
open JoinDelete.ReplyPath (Pending volume remaining balance credit reply)
variable {bad : List Point} {work : ℕ} {mid : ExtractorMove.Mem} {xs : List (Finset Point)}

open Merger.Physical (Base)
open Merger.Physical.SharedHandle (base_copy)

theorem Climbed.coordinates (path : Climbed hs ranks d p H node x S n T src dst xs work)
    (old : Base src.heap y) : Base dst.heap y := by
  induction path with
  | done => exact old
  | more v turn _ ih =>
    obtain ⟨w,record⟩ := turn
    obtain ⟨_,m,_,_,kept,call⟩ := record.record
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,one,_,_,_,fr,_⟩ := call.repaired.records
    obtain ⟨r,rd,hx,hy⟩ := old
    have live : Base m.heap y := ⟨_,kept _ r rd,hx,hy⟩
    exact ih (base_copy (one.coords live) fun f hf => fr.2.2 _ _ (by omega) (by omega))

theorem Journey.coordinates (journey : Journey hs ranks d p H node x S n s u J xs work)
    (old : Base H y) : Base J y := by
  obtain ⟨t,L,K,e,ys,cost,step_,sent,_,_⟩ := journey.path
  obtain ⟨_,done_⟩ := step_.run
  have lower := base_copy old (step_.trace.coordinates done_ old)
  obtain ⟨dst,_,path,g,image,fixed⟩ := sent.trace
  obtain ⟨row,rd,hx,hy⟩ := path.coordinates lower
  have here := image.localRow _ _ rd
  rw [fixed _ (Finmap.mem_of_lookup_eq_some lower.choose_spec.1)] at here
  exact ⟨_,here,by rw [row_apply,hx];rfl,by rw [row_apply,hy];rfl⟩

theorem Journey.stable (journey : Journey hs ranks d p H node x S n s u J xs work)
    {q : Point} (kept : readable d H q) : readable d J q := by
  obtain ⟨r,rd,hx⟩ := Option.map_eq_some_iff.mp kept.1
  have hy : r 1=.scalar q.2 := by simpa [FingerTree.Code.read,rd] using kept.2
  obtain ⟨v,lk,x,y⟩ := journey.coordinates (y:=⟨0,d.base q,q⟩) ⟨r,rd,hx,hy⟩
  exact ⟨Option.map_eq_some_iff.mpr ⟨v,lk,x⟩,Option.map_eq_some_iff.mpr ⟨v,lk,y⟩⟩

end Prepare.Operand.Index

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
