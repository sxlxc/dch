module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterStart
public import DCH.Hull.ChartBucketRisePatchCascadeComplete
import Mathlib.Tactic

/-! Uniform input for the registry program in both return cases. -/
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

variable {requested : List ℕ} {new_ : ℕ→ℕ} {hd₂ : ℕ}

def Produced (c : Config) (m : Fleet) (fb : Row) (x : Leaf) (first height : ℕ)
    (t : Tier (height+1)) (dst : Split.Log.Mem) (frame : Rows 6) (page : ℕ→ℕ) : Bool → Prop
  | false => ∃y,(growth c x first first (height+1) t).result=.one y ∧ y.1=t.1 ∧ dst.reg 45=.ptr (page y.1)
  | true => ∃left right v d hd cs ord nav,
    (growth c x first first (height+1) t).result=.two left right ∧
    Crowned c fb v dst (frame.keys∪images c m) (key c page (height+1) left)
      (key c page (height+1) right) (page first) d hd cs ord nav

structure Enterable (c post : Config) (m b : Fleet) (epoch : Epoch) (fb : Row) (x : Leaf)
    (height : ℕ) (t : Tier (height+1)) (dst : Split.Log.Mem) (frame source after : Rows 6)
    (page : ℕ→ℕ) (cursor : Word) (hasRoot : Bool) : Prop where
  desk : Desk post b epoch after dst.heap
  frame_ : Preserves frame (frozen post b dst.heap)
  payload : Preserves source (mask dst.heap (frame.keys∪images c m))
  old : LogAt c m fb x epoch.tree.fresh height t dst frame page cursor
  outcome : Produced c m fb x epoch.tree.fresh height t dst frame page hasRoot
  unused : Unused post (jobs epoch.tree.fresh hasRoot (growth c x epoch.tree.fresh epoch.tree.fresh (height+1) t).events)
  slots_ : Vacancies post b (mask (mask dst.heap (frame.keys∪images c m)) source.keys) page
    (jobs epoch.tree.fresh hasRoot (growth c x epoch.tree.fresh epoch.tree.fresh (height+1) t).events)

theorem swept_frame
    (eq : before.heap=own ∪ frame)
    (same : trash.toFinset=mid.heap.keys\(Insert.insert (fresh before.heap) before.heap.keys))
    (held : Preserves frame u.heap)
    (apart : Disjoint (trash.toFinset∪surround before frame) (post.area b))
    (away : Disjoint final_ frame.keys)
    (effect : Mutation ((clean u.heap trash).erase (fresh before.heap)) dst.heap final_) :
    Preserves frame (frozen post b dst.heap) := by
  intro i row rd
  have hit : i∈frame.keys := Finmap.mem_of_lookup_eq_some rd
  have prev : i∈before.heap.keys := by rw [eq,Finmap.keys_union];exact Finset.mem_union_right _ hit
  have clear : i∉trash.toFinset := by
    rw [same]
    exact fun bad => (Finset.mem_sdiff.mp bad).2 (Finset.mem_insert_of_mem prev)
  have off : i∉post.area b :=
    Finset.disjoint_left.mp apart (Finset.mem_union_right _ (Finset.mem_insert_of_mem hit))
  have ne : i≠fresh before.heap := fun e => fresh_free _ (e ▸ prev)
  rw [frozen,lookup_mask _ off,effect.outside _ (Finset.disjoint_right.mp away hit),
    Finmap.lookup_erase_ne ne,clean,lookup_mask _ clear]
  exact held _ _ rd

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
