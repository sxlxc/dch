module

public import DCH.Hull.ChartBucketRiseTreeFrame
public import DCH.Hull.ChartBucketSeekBound
import Mathlib.Tactic

/-! A finite footprint for the scratch rows of a physical binary zipper. -/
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

variable {ptr : Word} {fs : List (Page.Frame α)} {A : Finset ℕ}
inductive Raw (h : Rows 4) : Word → List (Page.Frame α) → Finset ℕ → Prop
  | nil : Raw h .nil [] ∅
  | cons {a sib : ℕ} {tail : Word} {fs : List (Page.Frame α)} {f : Page.Frame α} {A : Finset ℕ}
      (head : h.lookup a=some (ρ (PageEditMachine.side f) (.ptr sib) tail .nil))
      (free : a∉A) (rest : Raw h tail fs A) :
      Raw h (.ptr a) (f::fs) (Insert.insert a A)

theorem Raw.move (r : Raw h ptr fs A) (same : ∀i∈A,k.lookup i=h.lookup i) : Raw k ptr fs A := by
  induction r with
  | nil => exact .nil
  | cons head free _ ih =>
    exact .cons ((same _ (Finset.mem_insert_self ..)).trans head) free
      (ih (fun _ hi => same _ (Finset.mem_insert_of_mem hi)))

theorem Raw.size (r : Raw h ptr fs A) : A.card=fs.length := by
  induction r with
  | nil => simp
  | cons _ free _ ih => rw [Finset.card_insert_of_notMem free,ih,List.length_cons]


end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
