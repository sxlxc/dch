module

public import DCH.Hull.ChartBucketRisePatchCascadePublishExclusion
import Mathlib.Tactic

/-! The first recorded split establishes the full loop invariant from the actual bottom cut. -/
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

variable {labels : Finset ℕ} {layout' : ℕ→Layout} {marks' : ℕ→ℕ}

variable {labels' : Finset ℕ} {layouts : ℕ→Layout} {numbers : ℕ→ℕ}
    {E F B : Finset ℕ} {gr' : Carry.Results (height+1)}

variable {pg : ℕ→ℕ} {ev : Sentinels.Symbolic.Event} {events : List Sentinels.Symbolic.Event}
open Split.Log (Raw Region)

variable {idx' : ℕ} {ext : Rows 6} {R : Finset ℕ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem first_march {time space}
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (eq : before.heap=own ∪ frame)
    (old : Archive c own m epoch (frozen c m own) fb)
    (keys : Preserves source (frozen c m own))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (stable : Stream.Stable c own m epoch fb w)
    (logical : Packet.Current c epoch)
    (tree_ : StoredTree c m own source epoch fb ids layout_ marks height nodeX)
    (covered : Assigned ids height nodeX)
    (positive : 0<degree c.exponent)
    (made : BottomCut c post b own epoch fb height nodeX layout_ x mid r u v
      ((ancestors c layout_ marks x height nodeX ∅)∪images c m) l k' p d)
    (call : Rise.divide.Runs u v time space)
    (same : trash.toFinset=mid.heap.keys\(Insert.insert (fresh before.heap) before.heap.keys))
    (out : (growth c x epoch.tree.fresh j 1 (bottom c x height nodeX)).result=.two
      ((bottom c x height nodeX).1,l) (epoch.tree.fresh+2,k'))
    (events_ : (growth c x epoch.tree.fresh j 1 (bottom c x height nodeX)).events=
      [topEvent j 0 ((bottom c x height nodeX).1,l) (epoch.tree.fresh+2,k')])
    (saved : Preserves v.heap src.heap)
    (raw : Raw (Function.update c.page (epoch.tree.fresh+2) p) c.tag (visible src.heap trash ((ancestors c layout_ marks x height nodeX ∅)∪excluded c m (surround before frame)))
      fb (src.reg 57) cursor (growth c x epoch.tree.fresh j 1 (bottom c x height nodeX)).events)
    (add : Admissions epoch page post b h requested P b' k)
    (joint : Joint P.registry P.extra P.pages P.page P.point after db.links b')
    (signal_ : Signal page requested c (visible src.heap trash ((ancestors c layout_ marks x height nodeX ∅)∪excluded c m (surround before frame))) fb (src.reg 57) (growth c x epoch.tree.fresh j 1 (bottom c x height nodeX)).events h) :
    ∃labels layout' marks',March c post P m b b' own (mask mid.heap own.keys) source epoch fb ids layout_ marks (footprintAt c layout_ marks x height nodeX ∅) (guardedArea c m own mid (footprintAt c layout_ marks x height nodeX ∅))
      src.heap labels layout' marks' (ancestors c layout_ marks x height nodeX ∅) (protect trash ((ancestors c layout_ marks x height nodeX ∅)∪excluded c m (surround before frame))) 0 (growth c x epoch.tree.fresh j 1 (bottom c x height nodeX)) := by
  let z := bottom c x height nodeX
  let R := (ancestors c layout_ marks x height nodeX ∅)
  let B := (protect trash ((ancestors c layout_ marks x height nodeX ∅)∪excluded c m (surround before frame)))
  let ext := (mask mid.heap own.keys)
  let A := (footprintAt c layout_ marks x height nodeX ∅)
  let E := guardedArea c m own mid A
  have trees := tree_.owned old stable logical
  have active : z.1∈ids := (trees.bottom_input x).1
  have few : R⊆outsideZones c layout_ marks ids z.1 := (trees.whole tree_.zones x).2
  have full : B⊆guardedArea c m own mid (outsideZones c layout_ marks ids z.1) := by
    unfold B
    rw [guarded_eq start_ eq same]
    exact Finset.union_subset_union (Finset.Subset.refl _) (Finset.union_subset_union few (Finset.Subset.refl _))
  obtain ⟨_,_,_,_,_,_,_,phys⟩ := made.made
  have mem : epoch.tree.fresh+2∈siblings (growth c x epoch.tree.fresh j 1 (bottom c x height nodeX)).events := by
    rw [events_];exact List.mem_cons_self
  have name := signal_.back.name raw _ mem
  rw [Function.update_self] at name
  have ptr := phys.right.trans (congrArg Word.ptr name.symm)
  have later : Kept (Arena.project (mask v.heap B)) (Arena.project h) :=
    fun _ _ rd => signal_.later _ _ (NavigationSpliceRepack.projected
      (masked_keep saved (Finset.Subset.refl _)) _ _ rd)
  obtain ⟨l',r',plan,marks',match_,supp,fork⟩ := birth start_ eq old keys input stable logical tree_ covered
    positive made.full call full add joint (signal_.back.used _ mem) ptr later
  obtain ⟨rfl,rfl⟩ := BTree.Growth.two.inj (match_.symm.trans phys.outcome)
  have pre : March c post P m b b' own ext source epoch fb ids layout_ marks A E v.heap
      (Insert.insert (epoch.tree.fresh+2) ids) plan marks' R B 0 (growth c x epoch.tree.fresh j 1 (bottom c x height nodeX)) := by
    refine ⟨supp,fork.ledger,?_,?_,?_,?_⟩
    · intro i
      rw [events_,Finset.mem_insert]
      change _ ↔ i∈ids ∨ i∈[epoch.tree.fresh+2]
      rw [List.mem_singleton,or_comm]
    · intro i hit live
      refine fork.rewrite_.same _ (Finset.mem_erase.mpr ⟨?_,hit⟩)
      intro eq
      rw [eq] at live
      exact Finset.disjoint_right.mp (tree_.zones.others active) (few live)
        (Finset.mem_insert_of_mem (List.mem_toFinset.mpr List.mem_cons_self))
    · refine Peers.through (starting start_ eq tree_ add old A) fork.rewrite_ (Finset.subset_insert ..)
        active (Finset.mem_union_left _ (List.mem_toFinset.mpr List.mem_cons_self))
        (preserve_area made.fixed_.outside ?_)
      exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_right)
    · exact Shape.both out ⟨Finset.mem_insert_of_mem active,fun _ => fork.left⟩
        ⟨Finset.mem_insert_self ..,fun _ => fork.right⟩
  exact ⟨_,_,_,pre.more saved (Finset.Subset.refl _)⟩

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
