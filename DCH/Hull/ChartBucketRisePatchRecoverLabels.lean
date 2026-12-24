module

public import DCH.Hull.ChartBucketRisePatchRacked
import Mathlib.Tactic

/-! Read an addressed historical directory using the original record labels and the physical low-cut slots. -/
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


open NavigationTraversal (Canonical)
variable {p : Ports} {A : Finset ℕ} {e : Item α} {base : Rows 4}

def slotsFor (addr : α→ℕ) (base : Rows 4) (a : α) := Carry.slot base (addr a)

theorem Pin.relabel
    (old : Pin id (Carry.slot base) fb tag base (Patch.addressed addr e) p i) :
    Pin addr (slotsFor addr base) fb tag base e p i := by
  have actual := old.supply
  refine ⟨⟨actual.port,actual.desc,actual.lower,actual.upper,?_,actual.low,actual.high,actual.cut,actual.valid⟩,
    old.ptr,old.pair⟩
  cases actual.dir with
  | tip node => exact .tip node

theorem Foot.relabel
    (canonical : Canonical l)
    (old : Foot id (Pin id (Carry.slot base) fb tag base) h (mapped addr l) p A) :
    Foot addr (Pin addr (slotsFor addr base) fb tag base) h l p A := by
  induction canonical generalizing p A with
  | tip e =>
    rw [mapped] at old
    cases old with
    | tip read pin => exact .tip read pin.relabel
  | @link l r _ _ il ir =>
    rw [mapped_link] at old
    generalize eq : Page.link (mapped addr l) (mapped addr r)=q at old
    cases old with
    | tip => cases eq
    | fork left right site cut desc num off sep =>
      obtain ⟨_,_,_,_,rfl,rfl⟩ := Page.fork.inj eq
      exact .fork (il left) (ir right) site cut desc
        (by simpa only [route,mapped_low,mapped_high] using num) off sep

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
