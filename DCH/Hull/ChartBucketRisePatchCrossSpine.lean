module

public import DCH.Hull.ChartBucketRisePatchCrossDegree
import Mathlib.Tactic

/-! The descriptor heads in the returned heap uniquely determine both physical child lists. -/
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

open NavigationRepack (Resident)
open NavigationPublishSplit (Published available)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept Ref)
open PagePackMachine (Forest)
open Shield (More marker Visible)
open NavigationSpliceRepack (hide localKept)
open NavigationChildren (start)
open Incremental.ResidentBase (Image emptyImage)
open Merger.Physical.BridgeCode
variable {α : Type} {addr token : α→ℕ} {tag : Point→ℕ}
    {st : Sentinels.Symbolic.RecordKeys.Store α}
    {image : Image} {reg : ℕ} {item₁ item₂ : Item α}
    {A' B : Finset ℕ} {base : Rows 4}


open NavigationChildren (RowsAt)
variable {xs ys : List Cell}

theorem same_chain
    (left : RowsAt h xs) (right : RowsAt h ys)
    (ptr : NavigationChildren.start xs=NavigationChildren.start ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons _ _ => cases ptr
  | cons u xs ih =>
    cases ys with
    | nil => cases ptr
    | cons v ys =>
      obtain ⟨r,d⟩ := u
      obtain ⟨p,e⟩ := v
      obtain rfl := Word.ptr.inj (show Word.ptr r=.ptr p from ptr)
      have eq := Option.some.inj (left.1.symm.trans right.1)
      obtain rfl := Word.ptr.inj (show Word.ptr d=.ptr e from congrFun eq 0)
      exact congrArg (fun zs => (⟨r,d⟩ : Cell)::zs) (ih left.2 right.2 (congrFun eq 1))

structure Describes (h : Rows 6) (d : ℕ) (cs : List Cell) : Prop where
  head : ∃row,h.lookup d=some row ∧ row 4=NavigationChildren.start cs
  body : Spine h cs

theorem Describes.unique
    (left : Describes h d xs) (right : Describes h d ys) : xs=ys := by
  obtain ⟨_,rl,pl⟩ := left.head
  obtain ⟨_,rr,pr⟩ := right.head
  obtain rfl := Option.some.inj (rl.symm.trans rr)
  exact same_chain left.body.chain right.body.chain (pl.symm.trans pr)

theorem joined_same
    (left : Describes h d ((joined r i).take g))
    (right : Describes h p ((joined r i).drop g))
    (left' : Describes h d ((joined r j).take g))
    (right' : Describes h p ((joined r j).drop g)) : i=j := by
  have eq : joined r i=joined r j := by
    rw [←List.take_append_drop g (joined r i),left.unique left',right.unique right',List.take_append_drop]
  have diff := List.append_cancel_left (show r.pre++_ = r.pre++_ from eq)
  exact congrArg Cell.address (List.cons.inj (List.cons.inj diff).2).1

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
