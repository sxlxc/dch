module

public import DCH.Hull.ChartBucketRiseTreeBegin
import Mathlib.Tactic

/-! The two bottom repair programs leave the native return chain, pending
split list and cleanup pointers in the high registers. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


variable {A : Finset ℕ} {frame own after : Rows 6}

namespace Rise
open NavigationPublishSplit (footprint)
open Shield (More marker)
open NavigationCommit (higher)
open Merger.Physical.BridgeCode (Script Atom ops)
variable {k' : Side} {ord' nav' : List ℕ} {p hd hd' : ℕ}

open Enrol (Book Added Vacant expand)
variable {P : Config} {w' : Fin 6→Word} {book : Book} {s' t' : PairPage.Mem}

variable {P' : Config} {m' b' : Fleet} {src dst after_ : Split.Log.Mem}
    {id_ : Branch→ℕ} {node other : Branch} {pick : Branch→ℕ}

namespace ChildEdit
variable {names : Names} {g : ℕ} {a' : Layout}
open Incremental.ResidentBase (emptyImage)


namespace Ancestor
open Carry (Tip Tier Shelf Agree namedStore namedFocus Element)
open NavigationRepairFocus (prior following)
variable {height : ℕ} {parent : Tier (height+2)} {nodeX : Tier (height+1)}
    {page : ℕ→ℕ} {T L R : Layout}

open DCH.FingerTree.Code.Flow

theorem untouched {R K F : ℕ} {p : Routine R F} {s t : PointerMachine.Store (R+K) F}
    {time peak : ℕ} (call : (p.bank K).Runs s t time peak)
    (j : Fin (R+K)) (top : R≤j.val) : t.reg j=s.reg j := by
  have ne (i : Fin R) : j≠Fin.castAdd K i := by
    intro eq
    have := congrArg Fin.val eq
    simp only [Fin.val_castAdd] at this
    omega
  have step {a b : (p.bank K).machine.State} (st : (p.bank K).machine.step a=some b) :
      b.reg j=a.reg j := by
    cases a with
    | mk pc reg h =>
      cases op : p.code pc with
      | halt => simp [PointerMachine.step,Routine.machine,Routine.bank,Instruction.registers,op] at st
      | less x y yes no | arithmetic _ x y _ _ =>
        cases hx : reg (Fin.castAdd K x) <;> cases hy : reg (Fin.castAdd K y) <;>
          simp [PointerMachine.step,Routine.machine,Routine.bank,Instruction.registers,op,hx,hy] at st
        cases Option.some.inj st
        first | rfl | exact Function.update_of_ne (ne _) _ _
      | read x _ _ _ | write x _ _ _ =>
        cases hx : reg (Fin.castAdd K x) with
        | nil | scalar _ => simp [PointerMachine.step,Routine.machine,Routine.bank,Instruction.registers,op,hx] at st
        | ptr addr =>
          cases hr : h.lookup addr <;> simp [PointerMachine.step,Routine.machine,Routine.bank,
            Instruction.registers,op,hx,hr] at st
          cases Option.some.inj st
          first | rfl | exact Function.update_of_ne (ne _) _ _
      | release x _ =>
        cases hx : reg (Fin.castAdd K x) with
        | nil | scalar _ => simp [PointerMachine.step,Routine.machine,Routine.bank,Instruction.registers,op,hx] at st
        | ptr addr =>
          by_cases live : addr∈h <;> simp [PointerMachine.step,Routine.machine,Routine.bank,
            Instruction.registers,op,hx,live] at st
          rw [←Option.some.inj st]
      | equal _ _ _ _ | clear _ _ | constant _ _ _ | copy _ _ _ | alloc _ _ =>
        simp [PointerMachine.step,Routine.machine,Routine.bank,Instruction.registers,op] at st
        cases Option.some.inj st
        first | rfl | exact Function.update_of_ne (ne _) _ _
  have walk {a b : (p.bank K).machine.State} {duration space}
      (run : Trace (p.bank K).machine a b duration space) : b.reg j=a.reg j := by
    induction run with
    | refl => rfl
    | step st _ ih => exact ih.trans (step st)
    | weaken _ _ _ ih => exact ih
  obtain ⟨_,_,run⟩ := call
  exact walk run

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
