module

public import DCH.Hull.ChartBucketRisePatchCascadePublishComplete
public import DCH.Hull.ChartBucketRisePatchCascadeNumericZones
public import DCH.Hull.ChartBucketRisePatchScreenDivide
import Mathlib.Tactic

/-! Replay the actual overflow using every untouched page as a protected region. Neither replacement directory needs to inspect those pages. -/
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


namespace Publish
open Sentinels.Symbolic (nodes powers self writeRoots publish)
open SymbolicPath (cache_map contexts well_map cluster cluster_middle)
variable {n : ℕ} {t : Tier n} {v₀ : Tier (n+1)}
  {G H : Tier n → Prop} {g₀ g₁ : ℕ→Sentinels.Symbolic.Site}
  {gr : Carry.Results n} {rows : List ℕ}
  {shelf : Sentinels.Symbolic.Store (Tier n)}

variable {batch : Sentinels.Symbolic.Batch n} {wr : List Sentinels.Symbolic.Site}
    {fresh_ addr : ℕ} {valid : List ℕ}

variable {hasRoot : Bool} {requested : List ℕ} {marks : ℕ→ℕ}

variable {r' : Splice} {B : Finset ℕ}

structure Cleaved (c post : Config) (b : Fleet) (epoch : Epoch) (fb : Row) (x : Leaf)
    (z : Parent) (o : Ordering) (a : Layout) (r : Splice) (u v : Split.Log.Mem)
    (A : Finset ℕ) (l k' : Side) (j p d hd : ℕ) (ord nav ord' nav' : List ℕ) : Prop where
  prep : Up.Prepared c post epoch fb x z o a r u
  guard_ : Guard c post epoch fb x z o a r u A
  ready : MapAfter c post epoch fb x z o a r (masked a (c.page z.1) u.heap A)
  reserved : Reserved post b u.heap (c.page z.1) a
  made : Divided c post epoch fb x z o a r u v (b (c.page z.1)) A l k' j p d hd ord nav ord' nav'
  visible : ScreenPair (Locate.addr post 0) (flags a r epoch) v.heap fb post.tag
    (A∪(cells ((joined r j).drop (degree c.exponent))).toFinset)
    (A∪(cells ((joined r j).take (degree c.exponent))).toFinset)
    (c.page z.1) a.descriptor p d (namedSide c l) (namedSide c k')

theorem cleaved {time space}
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (eq : before.heap=own ∪ frame)
    (old : Archive c own m epoch (frozen c m own) fb)
    (keys : Preserves source (frozen c m own))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (stable : Stream.Stable c own m epoch fb w)
    (logical : Packet.Current c epoch)
    (tree_ : StoredTree c m own source epoch fb ids layout_ marks height nodeX)
    (positive : 0<degree c.exponent)
    (full : 2*degree c.exponent≤(bottom c x height nodeX).2.arity)
    (call : Rise.divide.Runs u v time space) :
    let z := bottom c x height nodeX
    let E := outsideZones c layout_ marks ids z.1
    ∃r' l k' j p d hd ord nav ord' nav',
      Cleaved c post b epoch fb x z (order c x (height+1) nodeX) (layout_ z.1) r' u v
        (guardedArea c m own mid E) l k' j p d hd ord nav ord' nav' := by
  have apart := ((tree_.owned old stable logical).whole tree_.zones x).1
  obtain ⟨r',prep,map_,guard_⟩ := start_.map_guard eq old keys input (apart.protected start_.writable old keys)
  obtain ⟨_,_,_,top⟩ := start_.stack
  have phys := start_.stage.reserved.physical
  obtain ⟨v',l,k',j,p,d,hd,ol,nl,or_,nr,run,made⟩ := Rise.divide_runs prep
    phys.contents guard_.wired guard_.safe top.page top.degree (top.right full) positive full start_.checked.cached
  obtain rfl := PairPage.identical call run
  refine ⟨r',l,k',j,p,d,hd,ol,nl,or_,nr,prep,guard_,map_,start_.stage.reserved,made,?_⟩
  exact divide_screen prep phys.contents guard_ top.page top.degree (top.right full)
    positive full start_.checked.cached call made

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
