module

public import DCH.Hull.ChartBucketRisePatchTrioLaunch
public import DCH.Hull.ChartBucketRisePatchPortPublish
import Mathlib.Tactic

/-! Reuse the fitting editor's register layout while the root-split event is drained through an auxiliary bank. -/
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

open Split.Log (high)
variable {ev : Sentinels.Symbolic.Event} {N M : ℕ}

open Arena (clearedRows)
open Split.Log (estimate Raw)
variable {view : Rows 6}

variable {u' v' : Device} {e₀ : Fin width_→Word}

open Perturb Filter IntervalTree.BTree
variable {ticket : Point→ℕ} {ids : List ℕ} {rs : List Sentinels.Symbolic.Report} {η : ℝ}
local notation "ExecutedRoot" => ChildEdit.Ancestor.Executed


local notation "ρ" => NavigationRoute.port
variable {before_ found : Full}

open ChildEdit.Ancestor.InPlacePort (degreeSlot)
namespace Adapter
open Renew (Cursor)
open Feed (Pins)
variable {before afterM : Renew.Mem} {row : Batch.Cell}

def copyDegree : Script L 6 := ops [.assignment (.copy (pin degreeSlot) degreeReg)]
def prepareRoot (field : Fin 6) : Program := .seq (lane 6)
  (((ChildEdit.Ancestor.InPlacePort.setup field).code (Renew.high 6)).bank width_) (copyDegree.code (lane 6))
def promote (field : Fin 6) : Program := .seq (lane 6) (prepareRoot field) (.seq (lane 6) bridge save)

theorem degree_off : pin degreeSlot≠degreeReg := by
  intro eq
  have same := congrArg Fin.val eq
  change PageKeyMachine.Width+64+0=PageKeyMachine.Width+47+15 at same
  omega

theorem degree_out (i : Fin R) : index i≠pin degreeSlot := by
  refine Fin.addCases (fun n h => ?_) (fun n h => ?_) i <;>
    have same := congrArg Fin.val h <;>
    simp [index,small_,pin,aux,degreeSlot,Renew.width,Carry.size] at same
  · have size : n.val<PageKeyMachine.Width+47+16 := n.isLt
    change n.val=PageKeyMachine.Width+64 at same;omega
  · change PageKeyMachine.Width+47+16+2+7+n.val=PageKeyMachine.Width+64 at same
    omega

theorem prepareRoot_runs (old : Framed c m before.heap frame epoch fb q z a w)
    (cursor : Cursor c w (.ptr j) before) (field : Fin 6) (rd : q.lookup j=some row)
    (ptr : row field=.ptr i) (extra : Fin width_→Word) :
    ∃u,(prepareRoot field).Runs (before.extend extra) u 11 before.size ∧ u.heap=before.heap ∧
      (base u).reg (ρ 22)=.ptr i ∧ (base u).reg (ρ 20)=c.root ∧ (base u).reg (ρ 21)=w ∧
      (wide u).extra (K:=16) 15=before.reg degreeSlot ∧ u.reg (pin degreeSlot)=before.reg degreeSlot ∧
      ∀j,u.reg (lane j)=before.reg (Renew.high j) := by
  let v := (((before.put (Renew.low 22) (.ptr i)).put (Renew.low 20) (before.reg (Renew.high 1))).put
    (Renew.low 21) (before.reg (Renew.high 2))).put (Renew.low 26) (before.reg degreeSlot)
  have ev : (ChildEdit.Ancestor.InPlacePort.setup field).exec before=some v := by
    simp [ChildEdit.Ancestor.InPlacePort.setup,ops,Script.exec,Atom.exec,Assignment.eval,v,Store.put,cursor.current,
      old.full.archive.reads _ _ (old.full.payload _ _ rd),ptr]
  let u := (v.extend extra).put degreeReg (before.reg degreeSlot)
  have init : copyDegree.exec (v.extend extra)=some u := by
    have same : (v.extend extra).reg (pin degreeSlot)=before.reg degreeSlot := by
      simp only [pin,Store.extend,Fin.addCases_left]
      simp [v,Store.put]
    simp [copyDegree,ops,Script.exec,Atom.exec,Assignment.eval,u,same]
  have both := Routine.seq_runs (lane 6)
    (((ChildEdit.Ancestor.InPlacePort.setup field).code (Renew.high 6)).bank_runs extra
      ((ChildEdit.Ancestor.InPlacePort.setup field).sound _ ev).1)
    (copyDegree.sound (lane 6) init).1
  have reg (l) : (base u).reg (ρ l)=v.reg (Renew.low l) := by
    rw [low]
    simp only [u,Store.put,Function.update_of_ne (off l)]
    simp only [key,pin,Store.extend,Fin.addCases_left]
  refine ⟨u,both.mono le_rfl (max_le le_rfl le_rfl),rfl,?_,?_,?_,?_,?_,?_⟩
  · rw [reg];simp [v,Store.put]
  · rw [reg];simp [v,Store.put,cursor.root]
  · rw [reg];simp [v,Store.put,cursor.nav]
  · rw [deg];simp [u,Store.put]
  · simp only [u,Store.put,Function.update_of_ne degree_off]
    simp only [pin,Store.extend,Fin.addCases_left]
    simp [v,Store.put]
  · intro l
    simp only [u,Store.put,Function.update_of_ne (separate l)]
    simp only [lane,pin,Store.extend,Fin.addCases_left]
    simp [v,Store.put]

end Adapter

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
