module

public import DCH.Hull.ChartBucketRisePatchFitZonePath
import Mathlib.Tactic

/-! The complete splice, ancestor loop and reclamation establish one new local layout together with its global ownership proof. -/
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

structure Revised (c post : Config) (m b : Fleet) (own k source : Rows 6) (fb : Row)
    (ids : Finset ℕ) (layout_ : ℕ→Layout) (marks : ℕ→ℕ) (z : Parent) (l : Side) (a : Layout) : Prop where
  ownership : MovedZones c post m own source ids layout_ marks z.1 a
  design : Zoning post b k source ids (Function.update layout_ z.1 a) marks
  local_ : LocalBottom post b (mask k (outsideZones c layout_ marks ids z.1)) source fb (z.1,l) a

theorem Revised.tab
    (change_ : Revised c post m b own k source fb ids layout_ marks z l a) :
    Writable post b k source fb (z.1,l) a := by
  exact writable_more change_.local_.1 (mask_keep _ _)

theorem Revised.built
    (change_ : Revised c post m b own k source fb ids layout_ marks z l a) :
    BuiltIn post b k source fb ids (Function.update layout_ z.1 a) marks 0 (z.1,l) := by
  rw [BuiltIn]
  dsimp only
  rw [Function.update_self,change_.ownership.protected]
  exact change_.local_

theorem revised
    (old : OwnedTree c m own source epoch fb ids layout_ marks height nodeX)
    (design : Zoning c m own source ids layout_ marks)
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (eq : before.heap=own ∪ frame) (dis : own.Disjoint frame)
    (data : InPlace c post m b own source epoch fb height nodeX yT layout_ x u.heap (mask dst.heap frame.keys))
    (made : FitReturn c post m b own frame source epoch fb height nodeX yT layout_ x before mid r u dst remaining)
    (sealed_ : Sealed ids layout_ marks (mask dst.heap frame.keys))
    (was : remaining=ancestors c layout_ marks x height nodeX ∅)
    (call : Up.fit.Runs u v (Rise.price c epoch x) (u.size+Rise.cap c epoch x))
    (edit : BottomEdit c post b own epoch fb height nodeX layout_ x mid r u v (remaining∪images c m) l)
    (later : Preserves (mask v.heap (remaining∪(mask mid.heap own.keys).keys)) (mask dst.heap frame.keys))
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (archive : Archive c own m epoch (frozen c m own) fb)
    (stable : Stream.Stable c own m epoch fb w)
    (keys : Preserves source (frozen c m own))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x))) :
    ∃a,Revised c post m b own (mask dst.heap frame.keys) source fb ids layout_ marks
      (bottom c x height nodeX) l a := by
  let z := bottom c x height nodeX
  let E := outsideZones c layout_ marks ids z.1
  let k := mask dst.heap frame.keys
  let B := remaining∪(mask mid.heap own.keys).keys
  obtain ⟨apart,sub⟩ := old.whole design x
  have large := start_.fence state eq archive keys input apart edit call
  obtain ⟨r',j,ord,nav,_,_,_,_,record_⟩ := start_.fit_page eq archive keys input apart large call
  let a := Flat.updated (layout_ z.1) r' epoch j ord nav
  have enough : B∪E⊆E∪(mask mid.heap own.keys).keys := by
    have le : remaining⊆E := was ▸ sub
    exact Finset.union_subset (Finset.union_subset_union le (Finset.Subset.refl _)) Finset.subset_union_left
  have inside : (B∪E)∪images post b⊆guardedArea c m own mid E :=
    (Finset.union_subset_union enough (Finset.Subset.refl _)).trans (area_inside start_.image_le)
  have subset_ : E⊆zoneSet c layout_ marks ids := zoneSet_mono (Finset.erase_subset ..)
  have payload : Preserves source (mask k E) := fun _ _ rd =>
    (lookup_mask _ (Finset.disjoint_right.mp (design.payload.mono_left subset_)
      (Finmap.mem_of_lookup_eq_some rd))).trans (made.reclaimed.keys _ _ rd)
  have mem : z.1∈epoch.tree.root.nodes := by
    rw [state.root_];exact (bottom_valid x state.layers.cached).1
  have linked := start_.linked eq stable archive mem
  have free : Disjoint E (images post b) := design.secondary.mono subset_ start_.image_le
  have result := LocalBottom.of_fit start_.stage record_ large.bound later inside free payload data.flight linked
  have shift : MovedZones c post m own source ids layout_ marks z.1 a :=
    MovedZones.of_keep design (old.bottom_input x).1 start_.stage.g (start_.pass eq).2 record_.one.made.keep
  have updated_ := shift.update rfl data.expansion
    (fun _ live off_ => made.ascended.alive eq dis live off_)
    (fun _ _ rd => mask_keep _ _ _ _ (keys _ _ rd)) sealed_
    (reserve_more result.1.reserved (mask_keep _ _))
  exact ⟨a,shift,updated_,result⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
