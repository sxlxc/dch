module

public import DCH.Hull.ChartSlotGroveTableRead
public import DCH.Hull.ChartSlotGroveLiftHandoff
import Mathlib.Tactic

/-! The entire ranked path preserves each projected scheduler row, through both the return and the reporting pass. -/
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
variable {src dst : ExtractorMove.Mem} {back : Word}

namespace Prepare.Operand.Index
open PointerMachine.RecordFields
open JoinDelete.ReplyPath (Pending volume remaining balance credit reply)
variable {bad : List Point} {work : ℕ} {mid : ExtractorMove.Mem} {xs : List (Finset Point)}

theorem Climbed.rank (path : Climbed hs ranks d p H node x S n T src dst xs work)
    (hi : i∈ranks) (before : src.heap.lookup i=some v) : dst.heap.lookup i=some v := by
  induction path with
  | done => exact before
  | more layer turn _ ih =>
    obtain ⟨_,out⟩ := turn
    obtain ⟨_,_,_,_,kept,call⟩ := out.record
    have old := kept _ _ before
    exact ih ((call.repaired.frame i (Finmap.mem_of_lookup_eq_some old) (layer.not_owned hi)).trans old)

theorem Journey.rank (journey : Journey hs ranks d p H node x S n s u J xs work)
    (hi : i∈ranks) (rd : H.lookup i=some v) (f : Fin 9) (ne : f≠6) :
    FingerTree.Code.read J i f=some (v f) := by
  obtain ⟨t,L,K,e,ys,cost,step_,sent,_,_⟩ := journey.path
  obtain ⟨_,done_⟩ := step_.run
  obtain ⟨dst,_,path,g,image,fixed⟩ := sent.trace
  have toK := (step_.trace.rank hi).trans rd
  have toL : FingerTree.Code.read L i f=some (v f) :=
    (step_.rank hi f ne).trans (Option.map_eq_some_iff.mpr ⟨_,rd,rfl⟩)
  obtain ⟨row,read,eq⟩ := Option.map_eq_some_iff.mp toL
  have after_ := path.rank hi read
  have fresh : FingerTree.Code.read dst.heap i f=some (v f) :=
    Option.map_eq_some_iff.mpr ⟨_,after_,eq⟩
  have translated := Lift.renamed_read image fresh
  have unchanged : HeapFrame.word g (v f)=v f := by
    cases tag : v f with
    | ptr a => rw [HeapFrame.word,fixed a (done_.keys e (step_.closed i _ toK f a tag))]
    | _ => rfl
  rw [unchanged,fixed i (Finmap.mem_of_lookup_eq_some read)] at translated
  exact translated

theorem Journey.over (journey : Journey hs m.keys d p H node x S n s u J xs work)
    (old : Over m H) : Over m J := by
  intro i hi
  obtain ⟨r,found⟩ := Finmap.mem_iff.mp hi
  obtain ⟨v,rd,eq⟩ := old.lookup found
  obtain ⟨z,hit,_⟩ := Option.map_eq_some_iff.mp (journey.rank hi rd 0 (by decide))
  rw [project_lookup,hit,found,Option.map_some,←eq]
  apply congrArg some
  funext f
  have kept := journey.rank hi rd (Fin.castAdd 3 f) (by fin_cases f <;> decide)
  rw [FingerTree.Code.read,hit,Option.map_some] at kept
  exact Option.some.inj kept

end Prepare.Operand.Index

namespace Upward
variable {work : ℕ} {xs : List (Finset Point)}

theorem Shipment.over (receipt : Shipment hs m.keys d p H node x S n s u J xs work)
    (old : Over m H) : Over m J := by
  obtain ⟨_,_,_,journey,more,_⟩ := receipt.stage
  exact (journey.over old).more more

end Upward

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
