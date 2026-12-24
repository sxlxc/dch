module

public import DCH.Hull.ChartBucketRisePatchCascadePublishCrownShape
import Mathlib.Tactic

/-! Attach the split siblings below a disjoint, newly created root and preserve both subtrees. -/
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

theorem crown_relabel
    (made : Crowned c fb u v A (key c pg (height+1) lhs) (key c pg (height+1) rhs) p d hd cs ord nav)
    (same : P.tag=c.tag) (left : P.page lhs.1=pg lhs.1) (right : P.page rhs.1=pg rhs.1)
    (top : P.page i=p) :
    Crowned P fb u v A (key P P.page (height+1) lhs) (key P P.page (height+1) rhs)
      (P.page i) d hd cs ord nav := by
  have key_ (t : Tier (height+1)) (eq : P.page t.1=pg t.1) :
      key P P.page (height+1) t=key c pg (height+1) t := by
    obtain ⟨j,s⟩ := t
    change P.page j=pg j at eq
    rw [Carry.key_node,Carry.key_node,Carry.datum,Carry.datum,eq,same]
  rw [key_ _ left,key_ _ right,top]
  exact ⟨same.symm ▸ made.built,same.symm ▸ made.bound,made.free,
    fun keys => same.symm ▸ made.seed keys,made.ptr,made.saved⟩

structure Top (post P : Config) (b b' : Fleet) (h frame source : Rows 6) (fb : Row)
    (labels : Finset ℕ) (n : ℕ) (t : Tier (n+1)) (layouts : ℕ→Layout) (numbers : ℕ→ℕ) : Prop where
  ledger : Ledger post P b b' h frame source labels layouts numbers
  mem : Member labels n t
  current : (nodes (n+1) t).Nodup → Scaffold post P b' (mask h frame.keys) fb labels layouts numbers true n t

variable (made : Crowned P fb u v A (key P P.page (height+1) lhs) (key P P.page (height+1) rhs)
    (P.page i) d hd cs ord nav)
include made

theorem crown_result
    (occupied : post.area b⊆u.heap.keys)
    (supp : Hold post P b b' u.heap frame source)
    (ledger_ : Ledger post P b b' u.heap frame source labels layout' marks')
    (unused : i∉labels) (active : P.active i)
    (slot_ : b' (P.page i)=Enrol.start hd)
    (away : P.page i∉A) (sub : frame.keys∪images P b'⊆A)
    (lo : Shape post P b' (mask u.heap frame.keys) fb labels layout' marks' height lhs)
    (hi : Shape post P b' (mask u.heap frame.keys) fb labels layout' marks' height rhs) :
    ∃layouts numbers,Top post P b b' v.heap frame source fb (Insert.insert i labels) (height+1)
      (Sentinels.Symbolic.pair i lhs rhs) layouts numbers := by
  obtain ⟨numbers,ledger,step⟩ := crown_ledger made occupied supp ledger_ unused active rfl slot_
  let target := Insert.insert i labels
  let layouts := Function.update layout' i (rootLayout d hd ord nav cs id)
  let t := Sentinels.Symbolic.pair i lhs rhs
  have pieces (e) (mem : e∈t.2.dir.items) :
      Shape post P b' (mask v.heap frame.keys) fb target layouts numbers height e.data := by
    have child_ : Shape post P b' (mask u.heap frame.keys) fb labels layout' marks' height e.data := by
      rcases List.mem_cons.mp mem with rfl|tail
      · exact lo
      obtain rfl := List.mem_singleton.mp tail
      exact hi
    exact child_.transfer step (Finset.subset_insert ..) (fun _ _ hit => hit) (hide made.built.keep _)
  have member : Member target (height+1) t :=
    ⟨Finset.mem_insert_self ..,fun e he => (pieces _ he).mem⟩
  refine ⟨layouts,numbers,ledger,member,?_⟩
  intro nd
  rw [Scaffold,show layouts t.1=rootLayout d hd ord nav cs id from Function.update_self ..]
  exact ⟨crown_metadata made ledger member nd,crown_station made away sub,
    fun _ hit => (pieces _ hit).sc (staged_child nd hit)⟩

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
