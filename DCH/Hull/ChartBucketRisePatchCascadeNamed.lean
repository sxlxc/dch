module

public import DCH.Hull.ChartBucketRisePatchCascadeStep
public import DCH.Hull.ChartBucketRisePatchStockData
import Mathlib.Tactic

/-! A child split leaves old sibling addresses unchanged. The physical parent choice is precisely the symbolic repair. -/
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

theorem later (c : Config) (x : Leaf) (first j k : ℕ) (t : Tier k) :
    first<(growth c x first j k t).fresh := by
  induction k generalizing j with
  | zero =>
    simp only [growth,grow,Sentinels.Symbolic.growWrites,Sentinels.Symbolic.initial]
    split <;> simp
  | succ k ih =>
    rw [Carry.growth_succ,Carry.next]
    have old := ih t.1 (Carry.child c x k t)
    cases (fixPage c x k t (growth c x first t.1 k (Carry.child c x k t))).ret with
    | one => exact old
    | two => exact Nat.lt_succ_of_lt old

theorem searched (c : Config) (page : ℕ→ℕ) (x : Leaf) (k : ℕ) (t : Tier (k+1)) :
    ((namedStore c page k t).dir.seek (Key.named c.tag x) []).ret.1=namedFocus c page x k t := by
  have named := Page.seek_named c.tag (location page k) x t.2.dir []
  simp only [List.map_nil] at named
  exact congrArg (fun u => u.ret.1) named

theorem repaired
    (data : Data c m h source fb first height parent a)
    (agree : Agree c first page)
    (tagged : (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).result=.two lhs rhs) :
    ((namedStore c c.page (height+1) parent).repair (degree c.exponent) (namedFocus c c.page x (height+1) parent)
      (.two (key c page (height+1) lhs) (key c page (height+1) rhs))).ret=
    (fixPage c x (height+1) parent (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent))).ret.map
      (Sentinels.Symbolic.RecordKeys.Store.named c.tag (location page (height+1))) := by
  have line := agree_layer data.young agree
  have same : namedStore c page (height+1) parent=namedStore c c.page (height+1) parent := by
    simp only [namedStore,Sentinels.Symbolic.RecordKeys.Store.named,line]
  have focus_ : namedFocus c page x (height+1) parent=namedFocus c c.page x (height+1) parent := by
    rw [←searched,←searched,same]
  have named := Carry.page_named tagged c x parent page
  rw [same,focus_] at named
  exact congrArg (fun z => z.ret) named


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
