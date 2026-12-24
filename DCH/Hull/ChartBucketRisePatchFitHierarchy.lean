module

public import DCH.Hull.ChartBucketRisePatchFitMasks
import Mathlib.Tactic

/-! The no-split branch returns the recursive physical hierarchy on precisely the reclaimed caller subheap. -/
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

def Resting (c : Config) (m : Fleet) (own source : Rows 6) (epoch : Epoch) (fb : Row)
    (ids : Finset ℕ) (layout_ : ℕ→Layout) (x : Leaf) (height : ℕ) (t : Tier (height+1)) (remaining : Finset ℕ) :=
  let used := touched c layout_ (bottom c x height t) remaining
  Shelves c m (mask own used) source epoch fb ids layout_ x height t

theorem InPlace.hierarchy
    (done : InPlace c post m b own source epoch fb height nodeX yT layout_ x u.heap (mask dst.heap frame.keys))
    (made : FitReturn c post m b own frame source epoch fb height nodeX yT layout_ x before mid r u dst remaining)
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Archive c own m epoch (frozen c m own) fb)
    (keys : Preserves source (frozen c m own))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (apart : let z := bottom c x height nodeX
      Separate c own source fb z (layout_ z.1) remaining)
    (logical : Packet.Current c epoch)
    (resting : Resting c m own source epoch fb ids layout_ x height nodeX remaining) :
    let z := bottom c x height nodeX
    ∃a,Hierarchy (reopen post yT.1) b (mask dst.heap frame.keys) source (Split.inserted c epoch x)
      fb height yT (inventory c own ids layout_) (Function.update layout_ z.1 a) := by
  let z := bottom c x height nodeX
  have info := SymbolicPath.snapshot made start_ state logical
  have ret := made.symbolic start_ state
  have saved := FrozenBranch.of_fit done made eq dis ret info
  have unique := SymbolicPath.unique logical
  have free : epoch.tree.fresh+1∉epoch.tree.root.nodes :=
    fun hit => Nat.not_lt_of_ge (Nat.le_succ _) (older_node logical _ hit)
  rw [state.root_,Sentinels.Symbolic.Root.nodes] at unique free
  have prior_ : BeforePath c m own (mask own (touched c layout_ z remaining)) source epoch fb ids layout_
      x height nodeX := ⟨⟨state.layers.cached,unique,free⟩,state.layers,resting⟩
  obtain ⟨v,l,_,_,call,_,_,edit,_,later,walk⟩ := made.restored
  obtain ⟨r',j,ord,nav,_,_,_,_,record_⟩ := start_.fit_page eq old keys input apart edit call
  let a := Flat.updated (layout_ z.1) r' epoch j ord nav
  have sub := area_inside (mid:=mid) (own:=own) (remaining:=remaining) start_.image_le
  have tab := fit_writable start_.stage record_ later sub done.flight made.reclaimed.keys
  have distinct : Masks post (inventory c own ids layout_) (Function.update layout_ z.1 a) :=
    Masks.replace state.distinct start_.stage.g (start_.pass eq).2 record_.one.made.keep
  have level : (epoch.tree.extents z.1).height=1 := by
    rw [start_.checked.extent];rfl
  obtain ⟨lower_,cached,up⟩ := walk.relayer prior_ saved level info.cached a
  have bottom_ : AfterPath c post b own (mask dst.heap frame.keys) source (Split.inserted c epoch x) fb ids
      layout_ z.1 a 0 (z.1,l) := by
    rw [AfterPath,Layer]
    dsimp only
    rw [Function.update_self]
    exact ⟨lower_.layer.in_inventory (fun _ _ rd => rd),check tab.table cached info.limit,tab⟩
  exact ⟨a,info.root_,rfl,Layer.reopen_at (up bottom_) _,distinct,info.limit,done.flight.public_⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
