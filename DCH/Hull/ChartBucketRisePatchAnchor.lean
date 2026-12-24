module

public import DCH.Hull.ChartBucketRisePatchLink
import Mathlib.Tactic

/-! A terminal’s borrowed addresses are read from its child. The wrapper and every row owned by the parent are accounted for separately. -/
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


open PairPage (mask mask_keep mask_lookup mask_keys)
open NavigationBuildMachine (Bounds)
open QueryPageMachine (directory)
open BTree.Addressed.DirectoryMachine (Stored)
local notation "nodes" => PageCollectMachine.items

variable {L R p : Ports} {src dst : Item α → Ports → ℕ → Prop} {A B : Finset ℕ}
  {base : Rows 4} {arg : ℕ} {e : Item α}


open HierarchySeekMachine (Held)
open NavigationBuildMachine (Wrapped wrapRow)
variable {w_ : ℕ}

/-- Addresses at the tip are the exact words read from the child. -/
structure Pin (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (h : Rows 4)
    (e : Item α) (p : Ports) (arg : ℕ) : Prop where
  supply : Supply addr slot fb tag h e p arg
  ptr : Held h (addr e.data) 3 (.ptr p.descriptor)
  pair : ∃i j b,Held h (addr e.data) 1 (.ptr i) ∧ Held h i 3 (.ptr j) ∧
      Held h j 2 (.ptr arg) ∧ Held h j 3 (.ptr b) ∧
      Held h arg 1 (.ptr p.low) ∧ Held h b 1 (.ptr p.high)

def BuiltPage (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (base h : Rows 4)
    (l : Page α) (w : ℕ) (A : Finset ℕ) :=
  ∃p : Ports,h.lookup w=some (wrapRow p.descriptor p.node p.low p.high) ∧
    Foot addr (Pin addr slot fb tag base) h l p A ∧ w∉A

theorem BuiltPage.mono (b : BuiltPage addr slot fb tag base h l w_ A)
    (keep : Kept h k) : BuiltPage addr slot fb tag base k l w_ A := by
  obtain ⟨p,rd,lay,off⟩ := b
  refine ⟨p,keep _ _ rd,lay.move ?_ (fun _ _ _ _ h => h),off⟩
  intro i hi
  obtain ⟨v,rd'⟩ := Finmap.mem_iff.mp (lay.live hi)
  exact (keep _ _ rd').trans rd'.symm

theorem BuiltPage.live (b : BuiltPage addr slot fb tag base h l w_ A) : A⊆h.keys := by
  obtain ⟨_,_,lay,_⟩ := b
  exact lay.live

theorem Foot.binding (lay : Foot addr (Pin addr slot fb tag base) h l p A)
    (keep : Kept base h) : Binding addr slot fb tag h l p :=
  lay.bind fun _ _ _ _ proof => proof.supply.mono keep

theorem BuiltPage.wrapped (b : BuiltPage addr slot fb tag base h l w_ A)
    (keep : Kept base h) : Wrapped addr slot fb tag h l w_ := by
  obtain ⟨p,rd,lay,_⟩ := b
  have ready := lay.binding keep
  obtain ⟨key,nav⟩ := ready.nav
  exact ⟨_,_,_,_,key,rd,nav,ready.low,ready.high,ready.valid⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
