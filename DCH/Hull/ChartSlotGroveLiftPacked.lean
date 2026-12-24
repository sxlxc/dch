module

public import DCH.Hull.ChartSlotGroveLiftNames
import Mathlib.Tactic

/-! Run the return loop on two six-field machine rows per logical record. The peak equals the final footprint and the kept release list includes all allocations. -/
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
open PointerMachine.RecordFields
open JoinDelete.ReplyPath (Pending volume remaining balance credit reply)
variable {bad : List Point} {work : ℕ} {mid : ExtractorMove.Mem} {xs : List (Finset Point)}

variable {a b : Lift.Host 16}

/-- The witness contains the actual loop on nine-field rows and the
renaming into the final packed heap. -/
structure Exit (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (H : Rows 9)
    (node : ℕ) (x : Merger.Physical.Cell) (S : Finset Point) (n : ℕ)
    (T : Finset Point) (src : ExtractorMove.Mem) (J : Rows 9)
    (xs : List (Finset Point)) (work : ℕ) : Prop where
  trace : ∃dst,finish.Runs src dst (7+work) dst.size ∧
    Climbed hs ranks d p H node x S n T src dst xs work ∧
    ∃g : Names,Embeds g ∅ dst.heap J ∧ ∀i∈src.heap.keys,g i=i

theorem packed (initial : Lift.Start a m frame L mate)
    (cur : Returning hs ranks d p H node x S n T (Lift.window a L)) :
    ∃b k J next xs work,(Lift.program finish).Runs a b (7*(7+work)) b.size ∧
      Lift.Start b k frame J next ∧ Kept L m mate J k next ∧
      Window d p S node (Lift.window b J) ∧ b.reg 8=.nil ∧
      b.size+6*(packet S p).length=a.size+6*(packet T p).length+14*reports p xs ∧
      Exit hs ranks d p H node x S n T (Lift.window a L) J xs work := by
  obtain ⟨dst,xs,work,go,path⟩ := full cur
  obtain ⟨b,k,g,J,next,run,post⟩ := Lift.translated growing go initial.ready initial.data
  have opened := Lift.opened_out go initial.ready growing
  have final_ := Lift.renamed_opened (a:=dst) opened post.image
  have eq : b.reg ∘ Lift.reg=HeapFrame.row g dst.reg := funext post.heap.ports
  have le := go.input_size
  have size := post.size
  have change_ := path.space
  obtain ⟨zero,win⟩ := path.output
  refine ⟨b,k,J,next,xs,work,run.mono le_rfl (by omega),
    ⟨by rw [eq];exact final_,by rw [eq];exact post.heap⟩,post.retains,
    rename win post.image post.held cur eq,?_,by omega,⟨dst,go,path,g,post.image,post.held⟩⟩
  change b.reg (Lift.reg 8)=_
  rw [post.heap.ports,HeapFrame.row_apply,zero];rfl

theorem Exit.live (sent : Exit hs ranks d p H node x S n T src J xs work) :
    ∃dst,Climbed hs ranks d p H node x S n T src dst xs work := by
  obtain ⟨dst,_,path,_⟩ := sent.trace
  exact ⟨_,path⟩

end Upward

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
