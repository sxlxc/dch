module

public import DCH.Hull.ChartBucketRiseAdapter
import Mathlib.Tactic

/-! Fetch the key from the report row and pass the configured degree to
the endpoint editor. The endpoint handle is justified by the permanent
source footprint of the represented chart. -/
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

local notation "ρ" => NavigationRoute.port
variable {before_ found : Full}

open Maintenance
open Sentinels.Symbolic (powers)
variable {xs : List Leaf} {rep : Sentinels.Symbolic.Report}

namespace Adapter
open Renew (Cursor)
open Feed (Pins)
variable {before afterM : Renew.Mem} {row : Batch.Cell}


def loadDegree : Script L 6 := ops [.assignment (.copy (aux 0) degreeReg)]
def setup (field : Fin 6) : Program := .seq (lane 6)
  (((Renew.setup field).code (Renew.high 6)).bank width_) (loadDegree.code (lane 6))
def save : Program := (Feed.save.code (Renew.high 6)).bank width_
def call (field : Fin 6) : Program := .seq (lane 6) (setup field) (.seq (lane 6) bridge save)

theorem off (j : Fin 47) : key j≠degreeReg := by
  intro eq
  have same := congrArg Fin.val eq
  change PageKeyMachine.Width+j.val=PageKeyMachine.Width+47+15 at same
  omega

theorem separate (j : Fin 7) : lane j≠degreeReg := by
  intro eq
  have same := congrArg Fin.val eq
  change PageKeyMachine.Width+47+16+2+j.val=PageKeyMachine.Width+47+15 at same
  omega

theorem setup_runs (old : Framed post m before.heap frame (interim c epoch xs) fb q z a w)
    (cursor : Cursor post w (.ptr j) before) (field : Fin 6) (rd : q.lookup j=some row)
    (ptr : row field=.ptr i) (extra : Fin width_→Word) :
    ∃u,(setup field).Runs (before.extend extra) u 9 before.size ∧ u.heap=before.heap ∧
      (base u).reg (ρ 22)=.ptr i ∧ (base u).reg (ρ 20)=post.root ∧ (base u).reg (ρ 21)=w ∧
      (wide u).extra (K:=16) 15=extra 0 ∧ ∀j,u.reg (lane j)=before.reg (Renew.high j) := by
  let v := ((before.put (Renew.low 22) (.ptr i)).put (Renew.low 20) (before.reg (Renew.high 1))).put
    (Renew.low 21) (before.reg (Renew.high 2))
  have ev : (Renew.setup field).exec before=some v := by
    simp [Renew.setup,ops,Script.exec,Atom.exec,Assignment.eval,v,Store.put,cursor.current,
      old.full.archive.reads _ _ (old.full.payload _ _ rd),ptr]
  let u := (v.extend extra).put degreeReg (extra 0)
  have init : loadDegree.exec (v.extend extra)=some u := by
    simp only [loadDegree,ops,Script.exec,Atom.exec,Assignment.eval,aux,Store.extend,Fin.addCases_right]
    rfl
  have both := Routine.seq_runs (lane 6)
    (((Renew.setup field).code (Renew.high 6)).bank_runs extra ((Renew.setup field).sound _ ev).1)
    (loadDegree.sound (lane 6) init).1
  have reg (l) : (base u).reg (ρ l)=v.reg (Renew.low l) := by
    rw [low]
    simp only [u,Store.put,Function.update_of_ne (off l)]
    simp only [key,pin,Store.extend,Fin.addCases_left]
  refine ⟨u,both.mono le_rfl (max_le le_rfl le_rfl),rfl,?_,?_,?_,?_,?_⟩
  · rw [reg];simp [v,Store.put]
  · rw [reg];simp [v,Store.put,cursor.root]
  · rw [reg];simp [v,Store.put,cursor.nav]
  · rw [deg];simp [u,Store.put]
  · intro l
    simp only [u,Store.put,Function.update_of_ne (separate l)]
    simp only [lane,pin,Store.extend,Fin.addCases_left]
    simp [v,Store.put]

theorem save_runs (s : State) :
    ∃t : Renew.Mem,∃e : Fin width_→Word,save.Runs s (t.extend e) 4 s.size ∧ t.heap=s.heap ∧
      t.reg (Renew.high 1)=s.reg (key 0) ∧ t.reg (Renew.high 2)=s.reg (key 1) ∧
      t.reg (Renew.high 0)=s.reg (lane 0) ∧ t.reg (Renew.high 3)=s.reg (lane 3) := by
  let u := s.base (K:=width_)
  let v := (u.put (Renew.high 1) (u.reg (Renew.low 0))).put (Renew.high 2) (u.reg (Renew.low 1))
  have ev : Feed.save.exec u=some v := by
    simp [Feed.save,ops,Script.exec,Atom.exec,Assignment.eval,v,Store.put]
  have run := (Feed.save.code (Renew.high 6)).bank_runs (s.extra (K:=width_)) (Feed.save.sound _ ev).1
  unfold u at run;rw [Store.extend_base] at run
  refine ⟨v,_,run,rfl,?_,?_,?_,?_⟩ <;> simp [v,Store.put] <;> rfl

end Adapter

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
