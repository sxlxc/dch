module

public import DCH.Hull.ChartBucketRisePatchCascadePublishHalt
import Mathlib.Tactic

/-! Recover the full physical split path, up to the first parent with free space or the root. -/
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
set_option maxHeartbeats 1300000 in
theorem replay_loop
    (joint : Joint c.registry c.extra c.pages c.page c.point own epoch.db.links m)
    (prior : ∀i∈ids,c.active i)
    (old : OwnedTree c m own source epoch fb ids layout_ marks height finalTree)
    (clear : Leeway c ids layout_ marks x A height finalTree)
    (st_ : Origin c post m b own epoch)
    (road : Road c m fb own source layout_ x epoch.tree.fresh barrier n₀ origin j changed_ remaining stack height finalTree)
    (footprint_ : remaining⊆A)
    (guard_ : (protect trash (remaining∪excluded c m barrier))⊆B)
    (keep : Preserves (mask own changed_) (clean u.heap trash))
    (anchor : AnchorLive u trash marker_)
    (part : marker_∈barrier) (positive : 0<degree c.exponent)
    (live : protect trash (remaining∪excluded c m barrier)⊆u.heap.keys)
    (small : frame.keys⊆barrier) (held : Preserves frame u.heap)
    (inside : changed_∪remaining⊆own.keys)
    (desk : Desk post b epoch after u.heap)
    (queued : Pending post b source (visible u.heap trash (remaining∪excluded c m barrier)) fb c.tag (u.reg 57)
      (growth c x epoch.tree.fresh j (n₀+1) origin).events)
    (input : Result c fb x epoch.tree.fresh j n₀ origin (remaining∪excluded c m barrier)
      trash stack u (layout_ origin.1).descriptor) :
    ∃v time peak,loop.Runs u v time peak ∧
      AnchorLive v trash marker_ ∧ Preserves frame v.heap ∧ Desk post b epoch after v.heap ∧
      Halt c post m b own ext source epoch fb ids layout_ marks A B x barrier trash
        n₀ origin j remaining u height finalTree v := by
  induction road generalizing u with
  | root =>
    rcases input with resolved|⟨unresolved,_⟩
    · exact ⟨u,_,_,Routine.while_done (reg:=62) (body:=step) resolved.2.2,
        anchor,held,desk,Or.inr ⟨_,_,_,_,_,∅,∅,.root,resolved,queued,by simp,footprint_,guard_,Walk.same⟩⟩
    have saved := unresolved
    obtain ⟨⟨_,_,_,_,_,_,out,_⟩,_,flag⟩ := unresolved
    have done : testStack.target u=some false := by
      simp [testStack,Comparison.target,flag,out.pending.end_,out.pending.zero,flagWord]
    exact ⟨u,_,_,Routine.while_done (reg:=62) (body:=step) done,anchor,held,desk,Or.inl ⟨saved,live,queued,Walk.same⟩⟩
  | @up n parent j W R N fs height t final_ f p U src_ data early link panel regular rest ih =>
    rcases input with resolved|⟨unresolved,addr⟩
    · have stock := (Stock.up panel regular).promote keep
      exact ⟨u,_,_,Routine.while_done (reg:=62) (body:=step) resolved.2.2,
        anchor,held,desk,Or.inr ⟨_,_,_,_,_,_,_,stock,resolved,queued,inside,footprint_,guard_,Walk.same⟩⟩
    have more : testStack.target u=some true := by
      obtain ⟨⟨_,_,_,_,_,_,out,_⟩,_,flag⟩ := unresolved
      simp [testStack,Comparison.target,flag,out.pending.more,out.pending.zero,flagWord]
    obtain ⟨s,call,delta,safe,answer⟩ :=
      launch data link panel keep early rest.ceiling positive live addr unresolved.1
    have present := safe.anchor anchor (Finset.mem_union_right _ (Finset.mem_union_right _ part))
    obtain ⟨received,new_⟩ := launch_pending data link panel keep early rest.ceiling positive live addr
      unresolved.1 st_ desk queued call
    have inside' : edited W (layout_ parent.1) (c.page parent.1) ∪ N ⊆ own.keys := by
      apply Finset.Subset.trans _ inside
      refine Finset.union_subset (Finset.union_subset Finset.subset_union_left ?_)
        (panel.prior.trans Finset.subset_union_right)
      rw [←panel.current.page_]
      exact fun _ hit => Finset.mem_union_right _ (panel.covers (Finset.mem_insert_of_mem hit))
    have stay : Preserves frame s.heap := by
      intro i row rd
      apply safe.kept
      rw [←panel.current.page_]
      rw [(layout_ parent.1).outside _ _]
      · exact held _ _ rd
      · exact fun hit => Finset.disjoint_left.mp panel.clear
          (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hit))
          (Finset.mem_union_right _ (Finset.mem_union_right _ (small (Finmap.mem_of_lookup_eq_some rd))))
    have under : protect trash (N∪excluded c m barrier)⊆B :=
      (Finset.union_subset_union (Finset.Subset.refl _) panel.current.future).trans guard_
    obtain ⟨v,_,_,run,out,stored,last,halt⟩ :=
      ih old clear (panel.prior.trans footprint_) under (safe.keep keep) present safe.live stay inside' received new_ answer
    refine ⟨v,_,_,Routine.while_step more call run,out,stored,last,Halt.prepend ?_ halt⟩
    intro P b' page h requested k add sig
    obtain ⟨parent_,pass⟩ := old_branch rest old clear
    exact replay_step joint st_ desk data panel prior parent_ pass footprint_ guard_ add link keep early rest.ceiling
      positive live addr unresolved.1 call sig

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
