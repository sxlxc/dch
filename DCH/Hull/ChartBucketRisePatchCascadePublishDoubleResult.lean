module

public import DCH.Hull.ChartBucketRisePatchCascadePublishLogged
import Mathlib.Tactic

/-! Finish the root split using the actual drain, root construction and registration. -/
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
set_option maxHeartbeats 1700000 in
theorem double_result {t₁ : Split.Log.Mem}
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra src r q)
    (eq : before.heap=own ∪ frame)
    (same : trash.toFinset=mid.heap.keys\(Insert.insert (fresh before.heap) before.heap.keys))
    (tree_ : StoredTree c m own source epoch fb ids layout_ marks height nodeX)
    (covered : Assigned ids height nodeX)
    (large : 256≤c.exponent) (logical : Packet.Current c epoch)
    (st_ : Origin c post m b own epoch)
    (desk : Desk post b epoch src.heap u.heap)
    (apart : Disjoint (trash.toFinset∪surround before frame) (post.area b))
    (arrive : Arriving c post m b own (mask mid.heap own.keys) source epoch fb ids layout_ marks (footprintAt c layout_ marks x height nodeX ∅) (guardedArea c m own mid (footprintAt c layout_ marks x height nodeX ∅)) x (surround before frame) trash height nodeX epoch.tree.fresh ∅ u)
    (pair : (growth c x epoch.tree.fresh epoch.tree.fresh (height+1) nodeX).result=.two lhs rhs)
    (agree : Agree c epoch.tree.fresh pg)
    (log : Raw pg c.tag (visible u.heap trash (∅∪excluded c m (surround before frame))) fb (u.reg 57) cursor
      (logs c epoch x height nodeX))
    (queued : Pending post b source (visible u.heap trash (∅∪excluded c m (surround before frame))) fb c.tag (u.reg 57)
      (logs c epoch x height nodeX))
    (tidy : Drained u v trash (fresh before.heap))
    (available : (frame.keys∪images c m)⊆v.heap.keys)
    (made : Crowned c fb v t₁ (frame.keys∪images c m) (key c pg (height+1) lhs) (key c pg (height+1) rhs)
      p d hd cs ord nav)
    (done : Filed c post P m b b' epoch fb x height nodeX t₁ dst frame source src.heap page true) :
    Installed c post m b epoch fb x height nodeX dst frame source src.heap := by
  have pass := after_sweep (remaining:=∅) (c:=c) (m:=m) (before:=before) (frame:=frame)
    (by rw [Finset.empty_union];exact tidy.surround before frame)
    (u:=u) (trash:=trash) (dst:=v)
  have keep : Preserves (visible u.heap trash (∅∪excluded c m (surround before frame)))
      (mask t₁.heap (frame.keys∪images c m)) :=
    fun _ _ rd => masked_keep made.built.keep (Finset.Subset.refl _) _ _ (pass _ _ rd)
  have reg := (made.saved 57 (by decide)).trans (tidy.reg 57 (by decide) (by decide))
  have signal_ := logged done rfl reg keep
  obtain ⟨_,labels,layouts,numbers,active⟩ := arrive done.registry done.stored.joint signal_
  obtain ⟨occupied,supp,ledger_,_⟩ := drain_ledger active.ledger active.supp
    (exclusion start_ eq same) desk apart eq same tidy (fun _ _ rd => pass _ _ (queued.2.1 _ _ rd))
  have names_ := active.roster.address st_ tree_.zones.active signal_.back done.registry log agree
  have pieces := active.pieces
  unfold Shapes at pieces
  rw [pair] at pieces
  have left_ := pieces lhs List.mem_cons_self
  have right_ := pieces rhs (List.mem_cons_of_mem _ List.mem_cons_self)
  have top : epoch.tree.fresh∈(jobs epoch.tree.fresh true (logs c epoch x height nodeX)) := List.mem_cons_self
  obtain ⟨_,_,_,_,_,_,_,_,_,actual⟩ := done.staged.outcome
  have addr := Word.ptr.inj (actual.ptr.symm.trans made.ptr)
  have rootAddr := (done.registry.address _ top).trans addr
  have fresh_ : epoch.tree.fresh∉labels := by
    intro hit
    rcases (active.roster _).mp hit with prev|sib
    · exact Nat.lt_irrefl _ (tree_.ready.limit _ (tree_.zones.active _ prev))
    exact (List.nodup_cons.mp done.staged.unused.1).1 sib
  have slot_ : b' (P.page epoch.tree.fresh)=Enrol.start hd := by
    rw [done.registry.address _ top]
    apply incoming done.registry top
    rw [addr]
    have storage := crown_storage made
    obtain ⟨_,read,ptr,_⟩ := (Flat.base storage.contents storage.header).ports
    exact ⟨_,LeafPage.data read,ptr⟩
  have printed := crown_relabel made (done.registry.same_tag.trans st_.growth_.tag)
    (names_ _ left_.mem.top) (names_ _ right_.mem.top) rootAddr
  have off_ : P.page epoch.tree.fresh∉(frame.keys∪images c m) := by
    rw [rootAddr]
    exact fun hit => (made.built.apart _ (available hit)).2.2.2.1 rfl
  have sub : frame.keys∪images P b'⊆(frame.keys∪images c m) := by
    rw [done.registry.images_]
    exact Finset.union_subset_union (Finset.Subset.refl _) st_.image
  have pass' : Preserves (visible u.heap trash (∅∪excluded c m (surround before frame))) (mask v.heap frame.keys) := by
    rw [←mask_union] at pass
    exact fun _ _ rd => mask_keep _ _ _ _ (pass _ _ rd)
  obtain ⟨new_,marks_,built⟩ := crown_result printed occupied supp ledger_ fresh_
    ((done.registry.active _).mpr (.inl top)) slot_ off_ sub (left_.more pass') (right_.more pass')
  have tips := new_tips tree_.ready.layers.cached c x epoch.tree.fresh epoch.tree.fresh
  rw [pair] at tips
  have root_ : (Split.staged c epoch x).tree.root=.live (height+2) (Sentinels.Symbolic.pair epoch.tree.fresh lhs rhs) := by
    simp only [Split.staged,Split.changed,Sentinels.Symbolic.put,tree_.ready.root_]
    unfold growth grow at pair
    rw [pair]
  refine built.install start_ done tree_ covered large logical root_ ?_ ?_
  · intro e he
    rcases List.mem_cons.mp he with rfl|tail
    · exact tips lhs List.mem_cons_self
    obtain rfl := List.mem_singleton.mp tail
    exact tips rhs (List.mem_cons_of_mem _ List.mem_cons_self)
  · intro i
    change _ ↔ i∈ids ∨ i∈epoch.tree.fresh::siblings (growth c x epoch.tree.fresh epoch.tree.fresh (height+1) nodeX).events
    rw [Finset.mem_insert,active.roster i,List.mem_cons]
    tauto

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
