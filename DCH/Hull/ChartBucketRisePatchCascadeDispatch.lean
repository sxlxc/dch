module

public import DCH.Hull.ChartBucketRisePatchCascadeWaiting
import Mathlib.Tactic

/-! An overflowing parent appends its own split record. A fitting parent forwards the previously recorded tail. -/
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

open Split.Log (Raw Region)
variable {ev : Sentinels.Symbolic.Event} {events : List Sentinels.Symbolic.Event}
    {tag : Point→ℕ}

theorem dispatch_record
    (answer : Answer c fb x first j (height+1) parent above trash stack u)
    (fresh_ : Carry.Fresh first (height+1) (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)))
    (tagged : (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).result=.two lhs rhs)
    (full : 2*degree c.exponent≤parent.2.arity)
    (early : parent.1<first) (higher : j≤first)
    (agree : Agree c first page)
    (live : protect trash above⊆u.heap.keys)
    (log : Raw page c.tag (visible u.heap trash above) fb (u.reg 57) (.ptr (page parent.1))
      (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).events) :
    ∃v,note.Runs u v 50 (u.size+2) ∧ Appended u v ∧ Waiting c fb x first j (height+1) parent above trash stack v ∧
      ∃ev q,(growth c x first j (height+2) parent).events=ev::(growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).events ∧
        ev.sibling=(growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).fresh ∧ u.reg 45=.ptr q ∧
        let changed := Function.update page ev.sibling q
        Raw changed c.tag (visible v.heap trash above) fb (v.reg 57) (.ptr (changed j))
          (growth c x first j (height+2) parent).events := by
  obtain ⟨l,r,fixed⟩ := Carry.full (z:=parent) tagged full x
  let old := growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)
  have result : growth c x first j (height+2) parent=Sentinels.Symbolic.attach parent.1 j old (.two l r) := by
    rw [Carry.growth_succ,Carry.next,fixed]
  have out : (growth c x first j (height+2) parent).result=.two (parent.1,l) (old.fresh,r) := by
    rw [result];rfl
  rcases answer with ⟨_,one⟩ | ⟨a,b,pg,d,e,after,pins⟩
  · have impossible := one.growth_
    rw [out] at impossible
    contradiction
  obtain ⟨rfl,rfl⟩ := BTree.Growth.two.inj (out.symm.trans after.growth_)
  let changed := Function.update page old.fresh (pg old.fresh)
  have ag : Agree c first changed := agree.update fresh_ _
  have addr : changed parent.1=page parent.1 := (ag _ early).trans (agree _ early).symm
  obtain ⟨old_,pins'⟩ := retarget after pins ag ((ag _ early).trans (after.agree _ early).symm)
    (Function.update_self ..)
  have more : Raw changed c.tag (visible u.heap trash above) fb (u.reg 57) (.ptr (changed parent.1))
      old.events := by
    rw [addr]
    exact log.remap (fun ev he i hi => Function.update_of_ne (fresh_.below ev he i hi).ne _ _)
  have events : (growth c x first j (height+2) parent).events=
      topEvent j (height+1) (parent.1,l) (old.fresh,r)::old.events := by
    rw [result];rfl
  obtain ⟨v,run,done,step,wire,raw⟩ := capture old_ pins' live events more
  exact ⟨v,run,done,⟨result.symm ▸ fresh_.split early higher l r,_,_,_,_,_,step,wire,raw⟩,
    _,pg old.fresh,events,rfl,after.right_,raw⟩

theorem dispatch
    (answer : Answer c fb x first j (height+1) parent above trash stack u)
    (fresh_ : Carry.Fresh first (height+1) (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)))
    (tagged : (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).result=.two lhs rhs)
    (full : 2*degree c.exponent≤parent.2.arity)
    (early : parent.1<first) (higher : j≤first)
    (agree : Agree c first page)
    (live : protect trash above⊆u.heap.keys)
    (log : Raw page c.tag (visible u.heap trash above) fb (u.reg 57) (.ptr (page parent.1))
      (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).events) :
    ∃v,note.Runs u v 50 (u.size+2) ∧ Appended u v ∧ Waiting c fb x first j (height+1) parent above trash stack v := by
  obtain ⟨v,run,added,ready,_⟩ := dispatch_record answer fresh_ tagged full early higher agree live log
  exact ⟨v,run,added,ready⟩

theorem Step.raw
    (done : Step c fb u v p a slot (protect trash above) st site_ low high d de ls cell rs)
    (inside : (a.mask p).toFinset⊆remaining)
    (less : above⊆remaining) :
    Preserves (visible u.heap trash remaining) (visible v.heap trash above) := by
  intro i row rd
  rw [visible,mask_lookup] at rd
  split at rd
  · contradiction
  rename_i off
  have free : i∉protect trash above :=
    fun hit => off (Finset.union_subset_union (Finset.Subset.refl _) less hit)
  have clear : i∉a.mask p :=
    fun hit => off (Finset.mem_union_right _ (inside (List.mem_toFinset.mpr hit)))
  rw [visible,lookup_mask _ free]
  exact done.kept _ _ ((a.outside _ _ clear).trans rd)


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
