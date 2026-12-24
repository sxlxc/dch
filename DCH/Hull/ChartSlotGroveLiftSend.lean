module

public import DCH.Hull.ChartSlotGroveLiftPublish
import Mathlib.Tactic

/-! The caller receives the list head in register two. The reporting pass preserves the edited hull, the two guards and all previously reachable records. -/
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

open SingletonEdit (small)

def send : Descent.Program :=
  .seq 0 (loadCaller.code 0) (.seq 0 ((Lift.program publish).bank 19) (restore.code 0))

set_option maxRecDepth 4096 in
theorem send_runs (ok : Descent.Ready t L mate m frame) (closed : Lift.Closed L)
    (old : Window d p S node (output t L)) (zero : t.reg 8=.nil) :
    ∃u k J next,send.Runs t u (56*(packet S p).length+295) u.size ∧
      Descent.Ready u J next k frame ∧ Kept L m mate J k next ∧ Lift.Closed J ∧
      Window d p S node (output u J) ∧ u.reg 8=.nil ∧ Hands t u ∧ Extends L J ∧
      External d L J (packet S p) (u.reg 2) ∧ u.size=t.size+2*(packet S p).length := by
  have ev : loadCaller.exec t=some (loadedCaller t) := rfl
  have init : (loadCaller.code 0).Runs t (loadedCaller t) 36 t.size := (loadCaller.sound 0 ev).1
  have initial : Lift.Start (small (loadedCaller t)) m frame L mate := by
    obtain ⟨lo,hi,root⟩ := old.live
    have no : Lift.Live L .nil := by intro _ eq;cases eq
    have back : Lift.Live L (t.reg 8) := zero.symm ▸ no
    refine ⟨⟨closed,?_⟩,ok.heap,ok.dis,ok.release,ok.packed_,fun _ => rfl⟩
    intro i
    fin_cases i <;> first | exact no | exact lo | exact hi | exact root | exact back
  have start : Window d p S node (caller t L) := ⟨old.header,old.stored⟩
  obtain ⟨b,k,J,next,run,post,kept,ext,win,nil_,actual,size⟩ := publish_packed initial start zero
  let a := Store.extra (R:=18) (K:=19) (loadedCaller t)
  let u := b.extend a
  have bank := (Lift.program publish).bank_runs a run
  unfold small a at bank
  rw [Store.extend_base] at bank
  have ev : restore.exec u=some (restored u) := rfl
  have full_ := Routine.seq_runs 0 init (Routine.seq_runs 0 bank (restore.sound 0 ev).1)
  have time : restore.cost=12 := rfl
  have le : t.size≤b.size := run.input_size
  refine ⟨restored u,k,J,next,full_.mono (by omega) ?_,
    ⟨post.data.union,post.data.disjoint,post.data.heap,post.data.release⟩,
    kept,post.ready.1,⟨win.header,win.stored⟩,nil_,?_,ext,actual,size⟩
  · change max t.size (max b.size b.size)≤b.size;omega
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl


end Upward

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
