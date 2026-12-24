module

public import DCH.Hull.ChartBucketRisePatchCascadePublishDrain
import Mathlib.Tactic

/-! Allocate the final root layout and account for its cells in a disjoint volatile region. -/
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

variable {low high : Element}
    (made : Crowned c fb u v A low high p d hd cs ord nav)
include made

theorem crown_storage :
    Storage v.heap p (Enrol.start hd) (rootLayout d hd ord nav cs id) := by
  have built := made.built
  refine ⟨?_,built.spine,built.created.head,rfl⟩
  apply NavigationSpliceRepack.restrict built.created.resident cs built.spine.chain
  intro j mem
  obtain ⟨ordinary,history,site,desc,header⟩ := built.external j mem
  exact ⟨site,desc,header,ordinary,history,by simp⟩

theorem crown_ledger
    (occupied : post.area b⊆u.heap.keys)
    (supp : Hold post P b b' u.heap frame source)
    (ledger_ : Ledger post P b b' u.heap frame source labels layout' marks')
    (unused : i∉labels) (active : P.active i) (addr : P.page i=p)
    (slot_ : b' p=Enrol.start hd) :
    let out := Function.update layout' i (rootLayout d hd ord nav cs id)
    ∃numbers,Ledger post P b b' v.heap frame source (Insert.insert i labels) out numbers ∧
      Rewrite P u.heap v.heap labels (Insert.insert i labels) layout' out marks' numbers ∅ labels := by
  let L := rootLayout d hd ord nav cs id
  let out := Function.update layout' i L
  obtain ⟨m₀,ptr,_⟩ := marking (crown_storage made).contents
  have new_ (r) (hit : r∈u.heap.keys) : r∉L.mask p := by
    obtain ⟨cell,ordinary,history,site,desc,header⟩ := made.built.apart _ hit
    simp [L,Layout.mask,rootLayout,cell,ordinary,history,site,desc,header]
  have fresh_ : FreshPage post P b b' u.heap v.heap ∅ i L m₀ := by
    refine ⟨active,?_,?_,ptr,?_⟩
    · rw [addr,slot_]
      exact crown_storage made
    · rw [addr]
      exact fun _ hit _ _ => new_ _ (occupied hit)
    · rw [addr]
      intro r hr live
      rcases Finset.mem_insert.mp hr with rfl|mem
      · exact ((made.seed id).terminal _ ptr live).elim
      exact (new_ _ live (List.mem_toFinset.mp mem)).elim
  let numbers := Function.update marks' i m₀
  have built (j) (mem : j∈Insert.insert i labels) (off : j∉labels) :
      FreshPage post P b b' u.heap v.heap ∅ j (out j) (numbers j) := by
    obtain rfl := (Finset.mem_insert.mp mem).resolve_right off
    rw [show out _=L from Function.update_self ..,show numbers _=m₀ from Function.update_self ..]
    exact fresh_
  have step : Rewrite P u.heap v.heap labels (Insert.insert i labels) layout' out marks' numbers ∅ labels := by
    refine ⟨fun _ _ rd => made.built.keep _ _ (mask_keep _ _ _ _ rd),Finset.empty_subset _,
      Finset.Subset.refl _,by simp,?_,fun j mem off => (built j mem off).confined⟩
    intro j mem
    have ne : j≠i := fun eq => unused (eq ▸ mem)
    exact ⟨Function.update_of_ne ne _ _,Function.update_of_ne ne _ _⟩
  refine ⟨numbers,ledger_.edited supp step built ?_,step⟩
  intro j hj no k hk away ne
  exact (ne (((Finset.mem_insert.mp hj).resolve_right no).trans
    ((Finset.mem_insert.mp hk).resolve_right away).symm)).elim

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
