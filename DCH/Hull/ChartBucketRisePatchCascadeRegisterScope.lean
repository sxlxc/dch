module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterArchive
import Mathlib.Tactic

/-! Every event refers to an old node, an admitted sibling, or the new root. -/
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

open Sentinels.Symbolic (nodes)

theorem event_scope {t : Tier n}
    (ok : Cached epoch.tree.extents n t) (j : ℕ) (c : Config) (x : Leaf)
    (e : Sentinels.Symbolic.Event)
    (hit : e∈(growth c x epoch.tree.fresh j n t).events) :
    e.old∈nodes n t ∧ (e.parent∈nodes n t ∨
      e.parent=j ∧ ∃l r,(growth c x epoch.tree.fresh j n t).result=.two l r) := by
  induction n generalizing j with
  | zero =>
    simp only [growth,grow,Sentinels.Symbolic.growWrites,Sentinels.Symbolic.initial] at hit
    split at hit <;> simp at hit
  | succ n ih =>
    rw [Cached] at ok
    let z := Carry.child c x n t
    let sub := growth c x epoch.tree.fresh t.1 n z
    have above {i} (mem : i∈nodes n z) : i∈nodes (n+1) t :=
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,(focus_item c x ok.2 []).1,mem⟩)
    have below (mem : e∈sub.events) : e.old∈nodes (n+1) t ∧ e.parent∈nodes (n+1) t := by
      obtain ⟨old,parent_⟩ := ih (retrace (Sentinels.Symbolic.powers c.tag) x ok.2 []).1 t.1 mem
      exact ⟨above old,parent_.elim above (fun h => List.mem_cons.mpr (Or.inl h.1))⟩
    rw [Carry.growth_succ,Carry.next] at hit ⊢
    cases eq : (fixPage c x n t sub).ret with
    | one =>
      rw [eq,Sentinels.Symbolic.attach] at hit
      exact ⟨(below hit).1,Or.inl (below hit).2⟩
    | two =>
      rw [eq,Sentinels.Symbolic.attach] at hit
      rw [Sentinels.Symbolic.attach]
      rcases List.mem_cons.mp hit with rfl|mem
      · exact ⟨List.mem_cons_self,Or.inr ⟨rfl,_,_,rfl⟩⟩
      exact ⟨(below mem).1,Or.inl (below mem).2⟩

theorem Produced.cover {hasRoot : Bool}
    (outcome : Produced c m fb x epoch.tree.fresh height nodeX dst frame page hasRoot)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (hit : ev∈(growth c x epoch.tree.fresh epoch.tree.fresh (height+1) nodeX).events)
    (mem : j∈[ev.old,ev.sibling,ev.parent]) :
    j∈jobs epoch.tree.fresh hasRoot (growth c x epoch.tree.fresh epoch.tree.fresh (height+1) nodeX).events ∨
    j∈epoch.tree.root.nodes := by
  rw [state.root_]
  obtain ⟨old,parent_⟩ := event_scope state.layers.cached epoch.tree.fresh c x ev hit
  rcases List.mem_cons.mp mem with rfl|mem
  · exact Or.inr old
  rcases List.mem_cons.mp mem with rfl|mem
  · left
    have fresh_ := List.mem_map_of_mem (f:=Sentinels.Symbolic.Event.sibling) hit
    cases hasRoot
    · exact fresh_
    exact List.mem_cons_of_mem _ fresh_
  obtain rfl := List.mem_singleton.mp mem
  rcases parent_ with prior|⟨same,l,r,result⟩
  · exact Or.inr prior
  cases hasRoot
  · obtain ⟨y,done,_⟩ := outcome
    cases done.symm.trans result
  exact Or.inl (List.mem_cons.mpr (Or.inl same))

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
