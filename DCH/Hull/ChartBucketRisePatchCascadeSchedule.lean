module

public import DCH.Hull.ChartBucketRisePatchCascadeRoad
import Mathlib.Tactic

/-! Build every branch of the return path from the archived ownership and the physical page zones. -/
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
variable {marks : ℕ→ℕ}
theorem plan_path
    (old : OwnedTree c m own source epoch fb ids layout_ marks n₀ origin)
    (design : Zoning c m own source ids layout_ marks)
    (joint : Joint c.registry c.extra c.pages c.page c.point own epoch.db.links m)
    (apart : OffBranch c ids layout_ marks above n₀ origin)
    (empty : Disjoint own.keys barrier)
    (early : ∀i,c.active i → i<epoch.tree.fresh)
    (path : ∀W⊆branchZones c layout_ marks ids n₀ origin,Road c m fb own source layout_ x
      epoch.tree.fresh barrier n₀ origin j W above stack height nodeX) :
    let z := bottom c x n₀ origin
    let covered := ancestors c layout_ marks x n₀ origin above
    Separate c own source fb z (layout_ z.1) covered ∧
      ∃j stack,Road c m fb own source layout_ x epoch.tree.fresh barrier 0 z j (bottomRange c layout_ z)
        covered stack height nodeX := by
  induction n₀ generalizing j stack above with
  | zero =>
    have layer := old.layout
    rw [Layer] at layer
    exact ⟨old.separate design joint apart,j,stack,
      path _ (fun _ hit => zone_inside layer.1 (Finset.mem_insert_of_mem hit))⟩
  | succ n ih =>
    have layer := old.layout
    have view_ := old.stores
    rw [Layer] at layer
    rw [Standing] at view_
    have room := view_.1.mono (NavigationSpliceRepack.projected (mask_keep _ _))
    have picked := (focus_item c x layer.2.2.2 []).1
    have below := apart.child design old.clean.unique picked layer.1
    apply ih (j:=origin.1) (stack:=Carry.frame c x (n+1) origin::stack) (old.child picked) below
    intro W lower
    have outside : ∀i∈(m (c.page origin.1)).image.rows,
        i∉branchZones c layout_ marks ids n (Carry.child c x (n+1) origin) := by
      intro i hi
      have pages := joint.allocated _ layer.2.2.1.active
      exact Finset.disjoint_right.mp (design.secondary.mono_left branch_subset)
        (Finset.mem_biUnion.mpr ⟨_,pages,hi⟩)
    obtain ⟨_,_,_,_,panel,fit_⟩ := room.backed layer.2.2.1 (design.mark _ layer.1)
      (Zones_child design old.clean.unique picked layer.1) (apart.entry layer.1).symm outside lower
      (old.lowerSafe design joint apart x) joint empty (design.secondary.mono_left apart.covered)
    obtain ⟨final_,regular⟩ := (path _ (fit_.trans (Finset.union_subset (branch_below picked)
      (fun _ hit => zone_inside layer.1 (Finset.mem_insert_of_mem hit))))).regular
    have rest := path (edited W (layout_ origin.1) (c.page origin.1))
      (Finset.union_subset (lower.trans (branch_below picked))
        (fun _ hit => zone_inside layer.1 (Finset.mem_insert_of_mem hit)))
    exact .up layer.2.2.1 (early _ layer.2.2.1.active)
      (descriptor (old.child picked).layout.stored.physical) panel regular rest


structure Schedule (c : Config) (m : Fleet) (own source : Rows 6) (epoch : Epoch) (fb : Row)
    (ids : Finset ℕ) (layout_ : ℕ→Layout) (x : Leaf) (height : ℕ) (t : Tier (height+1))
    (remaining barrier : Finset ℕ) : Prop where
  apart : Separate c own source fb (bottom c x height t) (layout_ (bottom c x height t).1) remaining
  path : ∀j stack,Path c m own source epoch fb ids layout_ x 0 (bottom c x height t) j stack height t →
    Road c m fb own source layout_ x epoch.tree.fresh barrier 0 (bottom c x height t) j
      (bottomRange c layout_ (bottom c x height t)) remaining stack height t

theorem schedule
    (tree_ : StoredTree c m own source epoch fb ids layout_ marks height nodeX)
    (old : Archive c own m epoch (frozen c m own) fb)
    (stable : Stream.Stable c own m epoch fb w)
    (logical : Packet.Current c epoch)
    (eq : before.heap=own ∪ frame) (dis : own.Disjoint frame) (x : Leaf) :
    let remaining := ancestors c layout_ marks x height nodeX ∅
    Schedule c m own source epoch fb ids layout_ x height nodeX remaining (surround before frame) := by
  have owned := tree_.owned old stable logical
  have clear : OffBranch c ids layout_ marks ∅ height nodeX := ⟨Finset.empty_subset _,by simp⟩
  obtain ⟨apart,j,fs,road⟩ := plan_path (x:=x) (j:=epoch.tree.fresh) (stack:=[])
    owned tree_.zones old.index.joint clear (surround_free eq dis) tree_.ready.limit (fun _ _ => .root)
  obtain ⟨_,stock⟩ := road.regular
  refine ⟨apart,?_⟩
  intro j' fs' path
  obtain ⟨p₁,fr₁⟩ := Path.trace path
  obtain ⟨p₂,fr₂⟩ := Levels.trace (epoch:=epoch) stock.levels
  rw [pathFrames_zero] at fr₁ fr₂
  obtain rfl := (List.cons.inj (fr₁.trans fr₂.symm)).2
  rw [p₁,←p₂]
  exact road


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
