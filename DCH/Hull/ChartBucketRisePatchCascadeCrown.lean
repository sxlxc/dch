module

public import DCH.Hull.ChartBucketRisePatchCascadeNames
public import DCH.Hull.ChartBucketRisePatchSeed
import Mathlib.Tactic

/-! When a split reaches an empty path, allocate and build a new two-element root over the returned pages. -/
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

def rootArgs : Split.Log.Code := ops [.assignment (.copy 47 0),.assignment (.copy 45 1)]
def crown : Local := .seq 62 (rootArgs.code 62) (PairPage.program.bank 16)

structure Crowned (c : Config) (fb : Row) (u v : Split.Log.Mem) (A : Finset ℕ)
    (low high : Element) (p d hd : ℕ) (cs : List Cell) (ord nav : List ℕ) : Prop where
  built : PairPage.Built id (Carry.slot (region u.heap A)) fb c.tag low high u.heap v.heap p d hd cs ord nav
  bound : Shield.Visible id (Carry.slot (region u.heap A)) fb c.tag v.heap p hd (PairPage.pair low high) A
  free : ∀i,marker v.heap d=some (.ptr i) → i∉A
  seed : ∀keys,Seed fb c.tag u.heap v.heap A p (rootLayout d hd ord nav cs keys) (PairPage.pair low high)
  ptr : v.reg 45=.ptr p
  saved : ∀i : Fin 63,47≤ i.val → v.reg i=u.reg i

theorem crown_runs
    (left : Bounds id (Carry.slot (region u.heap A)) fb c.tag (region u.heap A) low)
    (right : Bounds id (Carry.slot (region u.heap A)) fb c.tag (region u.heap A) high)
    (live : A⊆u.heap.keys) (lo : u.reg 47=.ptr low.data) (hi : u.reg 45=.ptr high.data) :
    ∃v p d hd cs ord nav,crown.Runs u v 41065 (u.size+60) ∧ Crowned c fb u v A low high p d hd cs ord nav := by
  let ctx := (u.put 0 (u.reg 47)).put 1 (u.reg 45)
  have exec : rootArgs.exec u=some ctx := rfl
  let arg := ctx.base (R:=47) (K:=16)
  have widen : Kept (region u.heap A) (Arena.project arg.heap) := region_kept _ _
  have lo_ : arg.reg 0=.ptr (id low.data) := lo
  have hi_ : arg.reg 1=.ptr (id high.data) := hi
  obtain ⟨t,p,d,hd,cs,ord,nav,go,ptr,made⟩ :=
    PairPage.program_runs arg (left.mono widen) (right.mono widen) lo_ hi_
  have call := PairPage.program.bank_runs (ctx.extra (R:=47) (K:=16)) go
  unfold arg at call
  rw [Store.extend_base] at call
  let v := t.extend (ctx.extra (R:=47) (K:=16))
  have up : v.reg 45=.ptr p := (Flat.low t (ctx.extra (R:=47) (K:=16)) 45).trans ptr
  have full := Routine.seq_runs 62 (rootArgs.sound 62 exec).1 call
  have low' : Bounds id (Carry.slot (region u.heap A)) fb c.tag (Arena.project (mask arg.heap A)) low := by
    rw [mask_project];exact left
  have high' : Bounds id (Carry.slot (region u.heap A)) fb c.tag (Arena.project (mask arg.heap A)) high := by
    rw [mask_project];exact right
  obtain ⟨visible,free⟩ := Shield.pair go ptr made low' high' lo_ hi_ live
  refine ⟨v,p,d,hd,cs,ord,nav,full.mono (by decide) (max_le (Nat.le_add_right ..) le_rfl),
    made,visible,free,?_,up,?_⟩
  · intro keys
    exact seed_pair (a:=rootLayout d hd ord nav cs keys) arg low' high' lo_ hi_ live go ptr made
  · intro i heavy
    have pass : v.reg i=ctx.reg i := untouched (R:=47) (K:=16) call i heavy
    rw [pass]
    simp [ctx,Store.put,show i≠0 by omega,show i≠1 by omega]


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
