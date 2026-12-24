module

public import DCH.Hull.ChartBucketRisePatchCascadeCapture
import Mathlib.Tactic

/-! A suspended split carries its two operands, the computed list of events and the address of its parent. -/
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

def Waiting (c : Config) (fb : Row) (x : Leaf) (first j n : ℕ) (t : Tier (n+1))
    (upper : Finset ℕ) (trash : List ℕ) (stack : List Record) (u : Split.Log.Mem) :=
  let b := growth c x first j (n+1) t
  Carry.Fresh first (n+1) b ∧
  ∃left right page d e,Deferred c fb x first j n t left right page upper trash stack u d e ∧
    ReturnPins c page u n left right d e ∧
    Raw page c.tag (visible u.heap trash upper) fb (u.reg 57) (.ptr (page j)) b.events

def Settling (c : Config) (fb : Row) (x : Leaf) (first j n : ℕ) (t : Tier (n+1))
    (upper : Finset ℕ) (trash : List ℕ) (stack : List Record) (u : Split.Log.Mem) :=
  let b := growth c x first j (n+1) t
  Carry.Fresh first (n+1) b ∧ Single c fb x first j n t upper trash stack u ∧
    ∃page,Agree c first page ∧
      Raw page c.tag (visible u.heap trash upper) fb (u.reg 57) (.ptr (page t.1)) b.events

theorem retarget {new_ : ℕ→ℕ}
    (old : Deferred c fb x first j height nodeX lhs rhs page above trash stack u d de)
    (pins : ReturnPins c page u height lhs rhs d de)
    (agree : Agree c first new_)
    (l : new_ lhs.1=page lhs.1)
    (r : new_ rhs.1=page rhs.1) :
    Deferred c fb x first j height nodeX lhs rhs new_ above trash stack u d de ∧
      ReturnPins c new_ u height lhs rhs d de := by
  have lo : key c new_ (height+1) lhs=key c page (height+1) lhs := by
    obtain ⟨j,t⟩ := lhs
    rw [Carry.key_node,Carry.key_node,l]
  have hi : key c new_ (height+1) rhs=key c page (height+1) rhs := by
    obtain ⟨j,t⟩ := rhs
    rw [Carry.key_node,Carry.key_node,r]
  exact ⟨⟨old.growth_,old.same,by rw [l,old.left_],by rw [r,old.right_],old.first_,old.second_,
      old.pending,agree,by rw [lo];exact old.low,by rw [hi];exact old.high⟩,
    ⟨by rw [lo];exact pins.left,by rw [hi];exact pins.right,pins.degree_⟩⟩

theorem settle
    (answer : Answer c fb x first j (height+1) parent above trash stack v)
    (fresh_ : Carry.Fresh first (height+1) (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)))
    (tagged : (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).result=.two lhs rhs)
    (room : parent.2.arity<2*degree c.exponent)
    (agree : Agree c first page)
    (log : Raw page c.tag (visible v.heap trash above) fb (v.reg 57) (.ptr (page parent.1))
      (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).events) :
    Settling c fb x first j (height+1) parent above trash stack v := by
  obtain ⟨out,fixed⟩ := Carry.fits (z:=parent) tagged room x
  have single : Single c fb x first j (height+1) parent above trash stack v := by
    apply Or.resolve_right answer
    rintro ⟨l,r,pg,d,e,old,_⟩
    have impossible := old.growth_
    rw [Carry.growth_succ,Carry.next,fixed,Sentinels.Symbolic.attach] at impossible
    contradiction
  have result : growth c x first j (height+2) parent=Sentinels.Symbolic.attach parent.1 j
      (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)) (.one out) := by
    rw [Carry.growth_succ,Carry.next,fixed]
  unfold Settling
  rw [result]
  exact ⟨⟨fresh_.later,fresh_.below⟩,single,page,agree,log⟩


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
