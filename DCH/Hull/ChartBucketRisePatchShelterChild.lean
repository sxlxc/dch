module

public import DCH.Hull.ChartBucketRisePatchShelter
import Mathlib.Tactic

/-! The earlier descriptors and the endpoint source survive outside both child and root write regions. -/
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

open Patch (Plate sideArea Encased Face)
open NavigationRetirement (Owned)
open NavigationSpliceRepack (projected)
variable {α : Type} {addr flags_ : α→ℕ} {tag : Point→ℕ}
    {st : Sentinels.Symbolic.RecordKeys.Store α}
    {image : Incremental.ResidentBase.Image} {reg : ℕ}

variable {s₀ : Sentinels.Symbolic.RecordKeys.Store ℕ} {node₁ node₂ : Item α}

variable {slice : Finset ℕ}


variable (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
    ord nav ord' nav' names)

include all_

theorem separate_child {idx : ℕ} {side_ : Side}
    (fresh : ∀i∈v.heap.keys,i∉remaining)
    (live : remaining ⊆ (mask dst.heap frame.keys).keys)
    (phys : Storage v.heap (P.page idx) slot a')
    (mark : marker dst.heap a'.descriptor=marker v.heap a'.descriptor)
    (held_ : Preserves (a.kept (c.page z.1) u.heap) (a'.kept (P.page idx) v.heap))
    (rows : List.Forall₂ (Located post (masked a (c.page z.1) u.heap (frame.keys∪images post b))
      fb a'.slot) a'.children es)
    (same : PageCollectMachine.items (store P (idx,side_)).dir=es) :
    Separate P (mask dst.heap frame.keys) source fb (idx,side_) a' remaining ∧
      Disjoint remaining (a'.mask (P.page idx)).toFinset := by
  have clear (i) (hit : i∈a'.mask (P.page idx)) : i∉frame.keys :=
    fun mem => off (Payload.kept held_ (Payload.kept all_.intact.kept mem)) hit
  have away (i) (hi : i∈remaining) : i∉a'.mask (P.page idx) :=
    fun bad => fresh _ (phys.live _ bad) hi
  obtain ⟨keys_,bounds⟩ := held all_ held_
  have through : Preserves (a.kept (c.page z.1) u.heap) v.heap :=
    fun i row rd => a'.subset _ _ _ _ (held_ i row rd)
  refine ⟨⟨?_,?_,?_,?_⟩,Finset.disjoint_left.mpr (fun i hi mem => away _ hi (List.mem_toFinset.mp mem))⟩
  · intro i hi
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp (live hi)
    exact Finmap.mem_of_lookup_eq_some ((a'.outside _ _ (away _ hi)).trans rd)
  · rw [Aligned,same]
    apply move (renamed all_.ln rows)
    intro i row rd
    have old := Finmap.mem_of_lookup_eq_some (through _ _ (mask_keep _ _ _ _ rd))
    rw [masked,lookup_mask _ (fresh _ old)]
    exact mask_keep _ _ _ _ (bounds _ _ rd)
  · intro i row rd
    have old := Finmap.mem_of_lookup_eq_some (through _ _ (all_.st.payload _ _ rd))
    rw [masked,lookup_mask _ (fresh _ old)]
    exact keys_ _ _ rd
  · intro i hit
    rw [marker,lookup_mask _ (clear a'.descriptor (by simp [Layout.mask]))] at hit
    exact fresh _ (marker_live phys (mark.symm.trans hit))

theorem separate_both (cached : Cached epoch.tree.extents 1 z)
    (full : 2*degree c.exponent≤z.2.arity) (pos : 0<degree c.exponent)
    (fresh : ∀i∈v.heap.keys,i∉remaining)
    (live : remaining ⊆ (mask dst.heap frame.keys).keys) :
    let L := ChildEdit.first a r epoch j (degree c.exponent) ord nav
    let R := second a r epoch j (degree c.exponent) d hd ord' nav'
    (Separate P (mask dst.heap frame.keys) source fb (z.1,l) L remaining ∧
      Disjoint remaining (L.mask (P.page z.1)).toFinset) ∧
    (Separate P (mask dst.heap frame.keys) source fb (epoch.tree.fresh+2,k') R remaining ∧
      Disjoint remaining (R.mask (P.page (epoch.tree.fresh+2))).toFinset) := by
  have st := all_.st
  have ln := all_.ln
  have made := all_.made
  obtain ⟨lhs,rhs⟩ := contains st made
  obtain ⟨_,lk,rk⟩ := parts st made
  obtain ⟨_,_,ml,mr⟩ := registration all_
  have addr := (ln.old _ ((st.g.active _).mpr (Or.inr st.active))).2.1.trans
    (st.g.address _ st.active)
  have tag := ln.tag.trans st.g.tag
  obtain ⟨rows,_⟩ := all_.guarded.ready j
  refine ⟨separate_child all_ (slot:=b (c.page z.1)) fresh live ?_ ml ?_ (List.forall₂_take (degree c.exponent) rows)
      (items tag cached full pos st.prep.length made.outcome z.1).1,
    separate_child all_ (slot:=Enrol.start hd) fresh live ?_ mr ?_ (List.forall₂_drop (degree c.exponent) rows)
      (items tag cached full pos st.prep.length made.outcome (epoch.tree.fresh+2)).2⟩
  · rw [addr];exact ⟨lhs,made.split_.leftChildren,made.split_.left.head,st.header⟩
  · rw [addr];exact lk
  · rw [ln.sibling.1];exact ⟨rhs,made.split_.rightChildren,made.split_.right.head,rfl⟩
  · rw [ln.sibling.1];exact rk

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
