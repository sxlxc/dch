module

public import DCH.Hull.ChartBucketRisePatchPromote
import Mathlib.Tactic

/-! A pre-descent separation invariant for the selected bottom page. Derive the protected operand list for the actual allocation and register bank, using the pre-existing order_splice program specification. -/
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

structure Separate (c : Config) (h source : Rows 6) (fb : Row) (z : Parent) (a : Layout)
    (remaining : Finset ℕ) : Prop where
  live : remaining⊆(a.kept (c.page z.1) h).keys
  aligned : Aligned c (masked a (c.page z.1) h remaining) fb z a
  source_ : Preserves source (masked a (c.page z.1) h remaining)
  tip : ∀i,marker h a.descriptor=some (.ptr i) → i∉remaining

theorem rebind (prep : Prepared c post epoch fb x z o a r u)
    (heap : v.heap=u.heap) (low : ∀j : Fin 63,j≤2 → v.reg j=u.reg j) :
    Prepared c post epoch fb x z o a r v := by
  refine ⟨prep.children,prep.budget,?_,?_,?_,prep.prior,prep.length,
    (low 0 (by decide)).trans prep.cursor,(low 1 (by decide)).trans prep.first,
    (low 2 (by decide)).trans prep.second,?_,?_,?_⟩
  all_goals rw [heap]
  · exact prep.resident
  · exact prep.spine
  · exact prep.head
  · exact prep.low
  · exact prep.high
  · exact prep.wired

theorem Begun.pass
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (eq : before.heap=own ∪ frame) :
    Preserves own mid.heap ∧ Preserves own u.heap := by
  have previous : Preserves own mid.heap := by
    intro j row rd
    apply start_.reached.before
    rw [eq];exact First.retain _ _ _ _ rd
  obtain ⟨_,made⟩ := start_.enrolled
  refine ⟨previous,?_⟩
  rw [start_.returned.heap];exact fun j row rd => made.before _ _ (previous j row rd)

theorem Begun.guarded
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (eq : before.heap=own ∪ frame)
    (old : Archive c own m epoch (frozen c m own) fb)
    (keys : Preserves source (frozen c m own))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (apart : let z := bottom c x height nodeX
      Separate c own source fb z (layout_ z.1) remaining) :
    let z := bottom c x height nodeX
    let o := order c x (height+1) nodeX
    ∃r',Prepared c post epoch fb x z o (layout_ z.1) r' u ∧
      Guard c post epoch fb x z o (layout_ z.1) r' u ((mask mid.heap own.keys).keys∪remaining) := by
  let z := bottom c x height nodeX
  let a := layout_ z.1
  let e := mask mid.heap own.keys
  obtain ⟨previous,after_⟩ := start_.pass eq
  obtain ⟨union_,dis⟩ := extracted previous
  have union : (Seek.small mid).heap=own ∪ e := union_.trans (Finmap.union_comm_of_disjoint dis)
  have base : masked a (c.page z.1) (Seek.small mid).heap (e.keys∪remaining) =
      masked a (c.page z.1) own remaining := by
    rw [←masked_union,masked_frame union dis.symm]
  have live : e.keys∪remaining⊆(Seek.small mid).heap.keys := by
    rw [union,Finmap.keys_union]
    exact Finset.union_subset Finset.subset_union_right
      (fun j hj => Finset.mem_union_left _ (Payload.kept (a.subset _ _) (apart.live hj)))
  obtain ⟨_,frozen_⟩ := widen (LeafPage.lift_archive old previous)
  have prior_ : Preserves source (frozen c m mid.heap) := fun j row rd => frozen_ _ _ (keys j row rd)
  obtain ⟨_,made⟩ := start_.enrolled
  have tab := (enlarge_writable previous start_.writable).table
  obtain ⟨r',prep,_,_,wires⟩ := order_splice made start_.checked.unused prior_ input tab extra live
    (base.symm ▸ apart.aligned) (base.symm ▸ apart.source_)
  have re : Prepared c post epoch fb x z (order c x (height+1) nodeX) a r' u :=
    rebind prep start_.returned.heap start_.returned.keep
  refine ⟨r',re,Finset.union_subset (Payload.kept start_.stage.frame_.kept)
    (apart.live.trans (Payload.kept (a.mono _ after_))),?_,?_⟩
  · rw [start_.returned.heap];exact wires
  · intro j hit mem
    rcases Finset.mem_union.mp mem with bad|bad
    · exact start_.stage.frame_.tip _ hit bad
    · apply apart.tip j _ bad
      obtain ⟨row,rd,_⟩ := start_.writable.table.head
      rw [marker,rd]
      rwa [marker,after_ _ _ rd] at hit

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
