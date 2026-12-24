module

public import DCH.Hull.ChartBucketRisePatchCascadeRelease
import Mathlib.Tactic

/-! At a parent the arity branch either closes the split and starts a propagation of one child or publishes two descriptors for the next repair. -/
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


namespace Cascade
variable {lhs rhs : Tier (height+1)} {de : ℕ}
open Carry (Args)
open NavigationOverflow (sequence newCells)
open NavigationRepairFocus (prior following)
local notation "Entries" => Sentinels.Symbolic.RecordKeys.Store ℕ


variable {st : Entries} {site_ : Carry.Focus} {low high : Element} {ls rs : List Cell}
  {cell : Cell} {depth : ℕ}
variable {lo hi : ℕ} {sl sr : Entries} {other desc hdr : ℕ}

def Single (c : Config) (fb : Row) (x : Leaf) (first j n : ℕ) (t : Tier (n+1))
    (upper : Finset ℕ) (trash : List ℕ) (stack : List Record) (v : Split.Log.Mem) :=
  ∃y,Forward c fb (clean v.heap trash) c.page x first j n t y ∅ upper trash stack v

def Double (c : Config) (fb : Row) (x : Leaf) (first j n : ℕ) (t : Tier (n+1))
    (upper : Finset ℕ) (trash : List ℕ) (stack : List Record) (v : Split.Log.Mem) :=
  ∃left right page d e,Deferred c fb x first j n t left right page upper trash stack v d e ∧
    ReturnPins c page v n left right d e

def Answer (c : Config) (fb : Row) (x : Leaf) (first j n : ℕ) (t : Tier (n+1))
    (upper : Finset ℕ) (trash : List ℕ) (stack : List Record) (v : Split.Log.Mem) :=
  Single c fb x first j n t upper trash stack v ∨ Double c fb x first j n t upper trash stack v

theorem Step.answer (j : ℕ)
    (data : Data c m h source fb first height parent a)
    (agree : Agree c first page)
    (tagged : (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).result=.two lhs rhs)
    (early : parent.1<first)
    (pending : Suspended c v trash stack)
    (degree_ : v.reg 58=.scalar ((degree c.exponent:ℕ):ℝ))
    (done : Step c fb u v (c.page parent.1) a (m (c.page parent.1))
      (protect trash above) (namedStore c c.page (height+1) parent) (namedFocus c c.page x (height+1) parent)
      (key c page (height+1) lhs) (key c page (height+1) rhs) d de ls cell rs) :
    Answer c fb x first j (height+1) parent above trash stack v := by
  have named := repaired data agree tagged
  rcases done.result with ⟨room,cell_,ol,nl,side,lo,hi,root,made,vis,num,mark,bound⟩ |
    ⟨full,sl,sr,cell_,q,e,hdr,ol,nl,or_,nr,made,left,right⟩
  · obtain ⟨out,fixed⟩ := Carry.fits (z:=parent) tagged room x
    have eq := made.outcome
    rw [named,fixed] at eq
    have pack := BTree.Growth.one.inj eq
    rw [after_clean,←pack,Carry.datum_eq] at bound
    refine Or.inl ⟨(parent.1,out),?_,rfl,made.addr,⟨rfl,rfl,fun _ _ => rfl⟩,pending,?_⟩
    · rw [Carry.growth_succ,Carry.next,fixed];rfl
    · exact bound.2
  obtain ⟨l,r,fixed⟩ := Carry.full (z:=parent) tagged full x
  have eq := made.outcome
  rw [named,fixed] at eq
  obtain ⟨rfl,rfl⟩ := BTree.Growth.two.inj eq
  let next_ := (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).fresh
  let fresh_ := Function.update page next_ q
  have beyond : first<next_ := later _ _ _ _ _ _
  have unchanged : Agree c first fresh_ := by
    intro i hi
    rw [show fresh_ i=page i from Function.update_of_ne (hi.trans beyond).ne _ _]
    exact agree i hi
  have new_ : fresh_ next_=q := Function.update_self ..
  rw [after_clean,Carry.datum_eq] at left right
  refine Or.inr ⟨(parent.1,l),(next_,r),fresh_,a.descriptor,e,
    ⟨?_,rfl,?_,?_,made.first_,made.second_,pending,unchanged,?_,?_⟩,?_,?_,degree_⟩
  · rw [Carry.growth_succ,Carry.next,fixed];rfl
  · exact made.left_.trans (congrArg Word.ptr (unchanged _ early).symm)
  · exact made.right_.trans (congrArg Word.ptr new_.symm)
  · rw [Carry.key_node,unchanged _ early]
    exact left.2
  · rw [Carry.key_node,new_]
    exact right.2
  · change Held _ (fresh_ parent.1) 3 _
    rw [unchanged _ early]
    exact from_split made.twins.left
  · change Held _ (fresh_ next_) 3 _
    rw [new_]
    exact from_split made.twins.right


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
