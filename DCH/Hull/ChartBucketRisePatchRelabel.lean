module

public import DCH.Hull.ChartBucketRisePatchBorrow
import Mathlib.Tactic

/-! Transport a private page and its tip bindings to the literal page-address keys used on the return path. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys (Page Item Key)
open Sentinels.Symbolic.RecordKeys
local notation "ρ" => BTree.Addressed.DirectoryMachine.row
open Merger.Physical.BridgeCode (Script Atom ops assign)
open PageEditMachine (Kept Ref keyRow descRow)
open QueryPageMachine (separator endpoint midpoint)
open PageKeyMachine (KeyAt CutAt)
open scoped Classical

variable {α : Type} {addr slot : α→ℕ} {fb : Row} {tag : Point→ℕ}
    {l r : Page α} {h k : Rows 4} {i j d n hd a b x y z u v w : ℕ}


open PageSeekMachine (kept_keys)
open NavigationBuildMachine (wrapRow emit states emit_runs)
open PairPage (identical)
variable {base : Rows 4} {A B : Finset ℕ} {p : Ports}
    {src dst : Item α→Ports→ℕ→Prop} {st : Sentinels.Symbolic.RecordKeys.Store α}
    {side lo hi : ℕ}

open NavigationBuildMachine (Bounds)
open PageCollectMachine (items)
open BTree.Addressed.DirectoryMachine (Stored)
open NavigationTraversal (Canonical)
open QueryPageMachine (directory)
variable {root : ℕ}

open HierarchySeekMachine (Held)
variable {e : Item α} {pin' : Ports} {slot' : α→ℕ} {g : Rows 4}

def addressed (addr : α→ℕ) (e : Item α) : Item ℕ := ⟨addr e.data,e.lo,e.hi⟩
def mapped (addr : α→ℕ) : Page α → Page ℕ
  | .tip e => .tip (addressed addr e)
  | .fork lo hi x y l r => .fork lo hi x y (mapped addr l) (mapped addr r)

@[simp] theorem mapped_low (addr : α→ℕ) (l : Page α) : (mapped addr l).low=l.low := by cases l <;> rfl
@[simp] theorem mapped_high (addr : α→ℕ) (l : Page α) : (mapped addr l).high=l.high := by cases l <;> rfl
@[simp] theorem mapped_link (addr : α→ℕ) (l r : Page α) :
    mapped addr (.link l r)=Page.link (mapped addr l) (mapped addr r) := by
  simp [Page.link,mapped]

theorem Pin.addressed (old : Pin addr slot fb tag h e p i) :
    Pin id (Carry.slot h) fb tag h (addressed addr e) p i := by
  obtain ⟨a,b,d,page,head,low,high,left,right⟩ := old.pair
  have actual := old.supply
  have slot_ : Carry.slot h (addr e.data)=i := Carry.low_eq ⟨a,b,page,head,low⟩
  refine ⟨⟨slot_,actual.desc,actual.lower,actual.upper,?_,actual.low,actual.high,actual.cut,actual.valid⟩,
    old.ptr,a,b,d,page,head,low,high,left,right⟩
  cases actual.dir with
  | tip node => exact .tip node

theorem Foot.addressed (old : Foot addr (Pin addr slot fb tag base) h l p A) :
    Foot id (Pin id (Carry.slot base) fb tag base) h (mapped addr l) p A := by
  induction old with
  | tip read_ bound => exact .tip read_ bound.addressed
  | fork _ _ site sep desc num off sep_ il ir =>
    rw [mapped_link]
    exact .fork il ir site sep desc (by simpa only [route,mapped_low,mapped_high] using num) off sep_

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
