module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericCut
import Mathlib.Tactic

/-! Match the two child sublists to their symbolic arities for an arbitrary positive degree. -/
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

open Patch (Shell Ports Mutation Foot Pin)
open HierarchySeekMachine.Headers (Managed)
open HierarchySeekMachine (frameRow)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept)
open Carry (location)
open scoped Classical

variable {f_ : Shell} {pin_ pin' : Ports} {A' R₀ : Finset ℕ} {stack : List Record}
    {ptr tail : Word} {base heap : Rows 4} {cursor : Word}
    {src_ : Item ℕ → Ports → ℕ → Prop} {slots : ℕ→ℕ} {elem : Item ℕ}

local notation "paths" => Seek.frames

variable {trash : List ℕ} {frame_ : Record}

open Carry (key growth grow fixPage cost)
variable {child_ : Tier (height+1)} {first : ℕ}

variable {changed_ remaining above : Finset ℕ}

open Merger.Physical.BridgeCode (set assign)
open HierarchySeekMachine (flagWord)
variable {n₀ : ℕ} {origin updated : Tier (n₀+1)} {finalTree : Tier (height+1)}

variable {final_ : Finset ℕ} {marker_ : ℕ}

variable {before mid afterW : Seek.Full} {extra : Fin 16→Word} {ids : Finset ℕ} {layout_ : ℕ→Layout}
local notation "ξ" => NavigationRoute.port
open Registry.Native (fresh fresh_free)

open NavigationPublishSplit (Published available)
open NavigationSpliceRepack (localized projectedCore hide projected no_alias)
open NavigationChildren (start)
open PageEditMachine (Ref)

variable {cut : Finset ℕ}

variable {N M : ℕ}

variable {stop dst' : Up.Wide}

variable {barrier slice : Finset ℕ}

variable {r' : Splice} {B : Finset ℕ}

open Sentinels.Symbolic (nodes powers)
open SymbolicPath (Snapshot)
variable {tX : Tier n} {yT : Tier (height+1)}

variable {marks : ℕ→ℕ} {st : Sentinels.Symbolic.RecordKeys.Store ℕ} {tag : Point→ℕ}
open NavigationSpliceRepack (hide)
open PageResidentMachine (item)
open PageEditMachine (keyRow descRow)
open QueryPageMachine (endpoint)
open BTree.Addressed.DirectoryMachine (Stored)
variable {h₀ h₁ h₂ : Rows 4} {lo hi root_ : ℕ}

namespace Numeric
open NavigationCommit (core ParentTip)
open NavigationRetirement (Owned)
open PagePackMachine (Forest)
open Arena (clearedRows)
open NavigationSpliceRepack (projected)
variable {α : Type} {addr flag : α→ℕ}
  {s₀ s₁ s₂ : NavigationPageArena.Mem}
  {fallback : Item α} {xs : List (Item α)} {arity : ℕ}
  {prev old : List ℕ} {cell hd_ : ℕ} {head : Word}
  {image : Incremental.ResidentBase.Image}

open NavigationRepack (Resident)
open Patch (Encased)
open NavigationPublishSplit (available_kept)
local notation "Packed" => Sentinels.Symbolic.RecordKeys.Store.pack
variable {ys : List (Item ℕ)} {firstKey : Item ℕ}
local notation "beforeCore" => NavigationPublishSplit.available
variable {sL sR : NavigationPublishSplit.Mem} {fallbackL fallbackR : Item ℕ}
    {left right : List (Item ℕ)} {arityR reg' : ℕ}
    {pre tail_ : List Cell} {old_ : List ℕ} {c₀ : Cell}

theorem at_degree {time peak} {s t : NavigationPublishSplit.Mem} {r atRight : ℕ}
    {entries : List (Item ℕ)} {left right : Item ℕ}
    (resident : NavigationRepack.Resident (externalHeap s.heap cs) r L.descriptor L.header image n prev old_)
    (spine : Spine s.heap cs) (head : ∃ row,s.heap.lookup L.descriptor=some row ∧ row 4=NavigationChildren.start cs)
    (dest : s.reg 45=.ptr r) (degree : s.reg 26=.scalar (g:ℝ)) (rc : s.reg 48=.scalar (atRight:ℝ))
    (positive : 0<g) (interior : g<entries.length)
    (ltip : Ref id (beforeCore (externalHeap s.heap cs) r L.descriptor L.header prev old_) (.tip left) i)
    (rtip : Ref id (beforeCore (externalHeap s.heap cs) r L.descriptor L.header prev old_) (.tip right) j)
    (refs : List.Forall₂ (fun z e => Ref id (beforeCore (externalHeap s.heap cs) r L.descriptor L.header prev old_)
      (.tip e) z.descriptor) cs entries)
    (bounds : ∀e∈entries,NavigationBuildMachine.Bounds id slots fb tag (beforeCore (externalHeap s.heap cs) r L.descriptor L.header prev old_) e)
    (call : NavigationPartition.program.Runs s t time peak)
    (other : t.reg 45=.ptr reg') (second_ : t.reg 2=.ptr R.descriptor)
    (l_ : Output t.heap fb tag slots r L image n left (entries.take g) g)
    (r_ : Output t.heap fb tag slots reg' R emptyImage 0 right (entries.drop g) atRight) :
    Duplex t.heap fb tag r L (Packed left (entries.take g) g).ret ∧
    Duplex t.heap fb tag reg' R (Packed right (entries.drop g) atRight).ret := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g≠0)
  have inside : k<cs.length := refs.length_eq ▸ (by omega : k<entries.length)
  let pre := cs.take k
  let c := cs[k]
  let tail := cs.drop (k+1)
  have cut : cs.take (k+1)=pre++[c] := List.take_succ_eq_append_getElem inside
  have restore : pre++c::tail=cs := by
    change cs.take k++cs[k]::cs.drop (k+1)=cs
    rw [←List.drop_eq_getElem_cons inside,List.take_append_drop]
  have len : pre.length=k := by simp [pre,Nat.le_of_lt inside]
  have ln : entries.take (k+1)≠[] := by intro h;have := congrArg List.length h;simp [List.length_take,Nat.min_eq_left (Nat.le_of_lt interior)] at this
  have rn : entries.drop (k+1)≠[] := by intro h;have := congrArg List.length h;simp at this;omega
  have leftRefs := List.forall₂_take (k+1) refs
  rw [cut] at leftRefs
  have packed := partition (s:=s) (r:=r) (pre:=pre) (c:=c) (tail:=tail) (L:=L) (R:=R)
    (fallbackL:=left) (fallbackR:=right) (left:=entries.take (k+1)) (right:=entries.drop (k+1))
    (arityR:=atRight) (prev:=prev) (old_:=old_) (slots:=slots)
    (restore ▸ resident) (restore ▸ spine) (restore ▸ head) dest (len ▸ degree) rc ln rn
    (restore ▸ ltip) (restore ▸ rtip) (restore ▸ leftRefs) (restore ▸ List.forall₂_drop (k+1) refs)
    (fun e mem => restore ▸ bounds e (by simpa using mem)) call other second_
  rw [len] at packed
  exact packed l_ r_

end Numeric

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
