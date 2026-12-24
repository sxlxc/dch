module

public import DCH.Hull.ChartBucketRisePatchEndpointRun
import Mathlib.Tactic

/-! The insertion routine reads the two command fields and preserves the driver registers. -/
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

open Perturb Filter
namespace InPlacePort
open Renew (Cursor high)
open Feed (Pins)
local notation "κ" => Renew.low
local notation "ξ" => NavigationRoute.port

variable {N M : ℕ} {s₀ t₀ : Renew.Mem} {row : Batch.Cell}
    {s₁ t₁ : Renew.Mem} {cur : Word}

/-- Carry's last scratch register lies above the transaction bank. It holds the degree
    across both searches, the cursor operations and the final transaction. -/
def degreeSlot : Fin Renew.width := Fin.natAdd (Stream.R+5) (0 : Fin 8)

def setup (field : Fin 6) : Script Renew.width 6 := ops [
  .read (high 4) field (κ 22),.assignment (.copy (high 1) (κ 20)),
  .assignment (.copy (high 2) (κ 21)),.assignment (.copy degreeSlot (κ 26))]
def wide (s : Renew.Mem) := (s.base (K:=7)).base (K:=2)
def base (s : Renew.Mem) := (wide s).base (K:=16)
def work (onSplit : Local) := ((routed onSplit).bank 2).bank 7
def save : Script Renew.width 6 := ops [
  .read (high 1) 1 (κ 0),.read (κ 0) 3 (high 2)]
def call (onSplit : Local) (field : Fin 6) : Renew.Prog := .seq (high 6) ((setup field).code (high 6))
  (.seq (high 6) (work onSplit) (save.code (high 6)))

@[simp] theorem lane_key (l : Fin 7) (d : Fin 47) : high l≠κ d := by
  intro eq
  have same := congrArg Fin.val eq
  change PageKeyMachine.Width+47+16+2+l.val=PageKeyMachine.Width+d.val at same
  omega

@[simp] theorem aux_key (d : Fin 47) : degreeSlot≠κ d := by
  intro eq
  have same := congrArg Fin.val eq
  change PageKeyMachine.Width+64+0=PageKeyMachine.Width+d.val at same
  omega

@[simp] theorem keys_eq {d f : Fin 47} : κ d=κ f ↔ d=f := by
  refine ⟨fun eq => ?_,fun h => congrArg _ h⟩
  have same := congrArg Fin.val eq
  change PageKeyMachine.Width+d.val=PageKeyMachine.Width+f.val at same
  exact Fin.ext (Nat.add_left_cancel same)

theorem setup_runs (old : Endpoint c m s₁.heap frame epoch fb q w)
    (cursor : Cursor c w (.ptr j) s₁) (field : Fin 6) (rd : q.lookup j=some row)
    (ptr : row field=.ptr i) :
    ∃u,((setup field).code (high 6)).Runs s₁ u 8 s₁.size ∧ u.heap=s₁.heap ∧
      (base u).reg (ξ 22)=.ptr i ∧ (base u).reg (ξ 20)=c.root ∧ (base u).reg (ξ 21)=w ∧
      (base u).reg (ξ 26)=s₁.reg degreeSlot ∧ (∀j,u.reg (high j)=s₁.reg (high j)) ∧
      u.reg degreeSlot=s₁.reg degreeSlot := by
  let u := (((s₁.put (κ 22) (.ptr i)).put (κ 20) (s₁.reg (high 1))).put (κ 21)
    (s₁.reg (high 2))).put (κ 26) (s₁.reg degreeSlot)
  have seen : s₁.reg (high 4)=.ptr j := cursor.current
  have read := mask_keep _ _ _ _ (old.archive.reads _ _ (old.payload _ _ rd))
  have ev : (setup field).exec s₁=some u := by
    simp [setup,ops,Script.exec,Atom.exec,Assignment.eval,u,Store.put,seen,read,ptr]
  have low (l) : (base u).reg (ξ l)=u.reg (κ l) := rfl
  have root_ : s₁.reg (high 1)=c.root := cursor.root
  have nav : s₁.reg (high 2)=w := cursor.nav
  refine ⟨u,((setup field).sound _ ev).1,rfl,?_,?_,?_,?_,?_,?_⟩
  · rw [low];simp [u,Store.put]
  · rw [low];simp [u,Store.put,root_]
  · rw [low];simp [u,Store.put,nav]
  · rw [low];simp [u,Store.put]
  · intro l
    simp [u,Store.put]
  · simp [u,Store.put]

end InPlacePort

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
