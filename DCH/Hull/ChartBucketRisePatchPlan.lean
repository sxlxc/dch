module

public import DCH.Hull.ChartBucketRisePatchDirections
import Mathlib.Tactic

/-! The old navigation links suffice to walk from the resident root to the
changed child. Store the address of each fork and the unchanged outer
key in the original comparison frame. The plan here is a proof of the
static reads, with no extra input to the pointer machine. -/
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


variable {p q lo hi lv rv : ℕ} {s t : Mem}
variable {A B : Finset ℕ} {left_ : Bool} {ptr tail : Word}
open PairPage (mask mask_keep mask_lookup mask_keys)

variable {root : ℕ} {fs : List (Page.Frame α)} {f : Page.Frame α}
open HierarchySeekMachine (flagWord)
open Merger.Physical.BridgeCode (set)


structure Mark where
  goesLeft : Bool
  node : ℕ
  far : ℕ

def Mark.data (m : Mark) := cell m.goesLeft m.node m.far

variable {marks : List Mark} {leaf : ℕ}

inductive Plan (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) :
    Rows 4 → ℕ → ℕ → ℕ → List (Page.Frame α) → List Mark → ℕ → Finset ℕ → Prop
  | done {h : Rows 4} {n lo hi : ℕ} : Plan addr slot fb tag h n lo hi [] [] n ∅
  | left {h : Rows 4} {n d x y i j lo hi p q : ℕ} {r : Page α}
      {fs : List (Page.Frame α)} {marks : List Mark} {leaf : ℕ} {A : Finset ℕ}
      (site : Site (mask h A) n d x y i j)
      (cut : (mask h A).lookup x=some (sepRow p q))
      (sibling : Ready addr slot fb tag (outside (mask h A) d x y) r j q hi)
      (down : Plan addr slot fb tag (outside h d x y) i lo p fs marks leaf A) :
      Plan addr slot fb tag h n lo hi (.left r::fs) (⟨true,n,hi⟩::marks) leaf (touch A d x y)
  | right {h : Rows 4} {n d x y i j lo hi p q : ℕ} {l : Page α}
      {fs : List (Page.Frame α)} {marks : List Mark} {leaf : ℕ} {A : Finset ℕ}
      (site : Site (mask h A) n d x y i j)
      (cut : (mask h A).lookup x=some (sepRow p q))
      (sibling : Ready addr slot fb tag (outside (mask h A) d x y) l i lo p)
      (down : Plan addr slot fb tag (outside h d x y) j q hi fs marks leaf A) :
      Plan addr slot fb tag h n lo hi (.right l::fs) (⟨false,n,lo⟩::marks) leaf (touch A d x y)

variable (path : Plan addr slot fb tag h n lo hi fs marks leaf A)
include path

theorem Plan.mono (keep : Kept h k) : Plan addr slot fb tag k n lo hi fs marks leaf A := by
  induction path generalizing k with
  | done => exact .done
  | left site cut sib _ ih =>
    exact .left (site.mono (hide keep _)) (hide keep _ _ _ cut)
      (sib.mono (exclude (hide keep _) _ _ _)) (ih (exclude keep _ _ _))
  | right site cut sib _ ih =>
    exact .right (site.mono (hide keep _)) (hide keep _ _ _ cut)
      (sib.mono (exclude (hide keep _) _ _ _)) (ih (exclude keep _ _ _))

theorem Plan.live : A⊆h.keys := by
  induction path with
  | done => exact Finset.empty_subset _
  | left site _ _ down ih | right site _ _ down ih =>
    obtain ⟨_,_,r₁⟩ := site.desc
    obtain ⟨_,_,r₂⟩ := site.cut
    obtain ⟨_,r₃⟩ := site.numeric
    apply Finset.insert_subset (Finmap.mem_of_lookup_eq_some (trim _ _ r₁))
    apply Finset.insert_subset (Finmap.mem_of_lookup_eq_some (trim _ _ r₂))
    apply Finset.insert_subset (Finmap.mem_of_lookup_eq_some (trim _ _ r₃))
    intro i hi
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (ih hi)
    exact Finmap.mem_of_lookup_eq_some (prior _ _ rd)

omit path

inductive Back (h : Rows 4) : Word → List Mark → Word → Finset ℕ → Prop
  | done {tail : Word} : Back h tail [] tail ∅
  | cons {tail head : Word} {m : Mark} {marks : List Mark} {i : ℕ} {R : Finset ℕ}
      (here : h.lookup i=some (m.data tail)) (off : i∉R)
      (rest : Back h (.ptr i) marks head R) :
      Back h tail (m::marks) head (Insert.insert i R)

theorem Back.move (back : Back h tail marks ptr A) (keep : ∀i∈A,k.lookup i=h.lookup i) :
    Back k tail marks ptr A := by
  induction back with
  | done => exact .done
  | cons here off _ ih =>
    exact .cons ((keep _ (Finset.mem_insert_self ..)).trans here) off
      (ih (fun _ hi => keep _ (Finset.mem_insert_of_mem hi)))

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
