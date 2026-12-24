module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterClose
import Mathlib.Tactic

/-! A new root and its secondary header are disjoint from previously pending registrations. -/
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

theorem Crowned.registration
    (built : Crowned c fb u v A low high p d hd cs ord nav)
    (live : slice⊆u.heap.keys)
    (desk : Desk post b epoch after u.heap)
    (slots : Vacancies post b (mask u.heap slice) page requested) :
    Blank post b (mask v.heap slice) p hd ∧ Vacancies post b (mask (mask v.heap slice) {p,hd}) page requested := by
  have vacant := built.built.vacant desk.valid
  have ne (i) (hit : i∈u.heap.keys) := (built.built.apart _ hit).2.2.2
  refine ⟨?_,slots.move ?_⟩
  · apply Blank.hide (h:=v.heap)
    · refine ⟨⟨vacant.page,vacant.free,vacant.blank⟩,?_⟩
      obtain ⟨j,_,_,_,⟨_,rd,ptr⟩,_⟩ := built.bound
      obtain ⟨row,read,same⟩ := LeafPage.Numeric.physical rd
      intro r hit
      obtain rfl := Option.some.inj (read.symm.trans hit)
      have pg : row 0=.ptr j := (congrFun same 0).trans ptr
      exact ⟨_,pg⟩
    · exact fun hit => (ne _ (live hit)).1 rfl
    · exact fun hit => (ne _ (live hit)).2.2 rfl
  · intro i r rd
    obtain ⟨lo,_,hi⟩ := ne _ (Finmap.mem_of_lookup_eq_some (mask_keep _ _ _ _ rd))
    rw [lookup_mask _ (by simp [lo,hi])]
    exact masked_keep built.built.keep (Finset.Subset.refl _) _ _ rd

theorem unused_root
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (st_ : Origin c post m b own epoch)
    (result : (growth c x epoch.tree.fresh epoch.tree.fresh (height+1) nodeX).result=.two lhs rhs)
    (old : Unused post (siblings (growth c x epoch.tree.fresh epoch.tree.fresh (height+1) nodeX).events)) :
    Unused post (jobs epoch.tree.fresh true (growth c x epoch.tree.fresh epoch.tree.fresh (height+1) nodeX).events) := by
  obtain ⟨_,more,tail,es,avoid⟩ := root_names state result
  refine ⟨List.nodup_cons.mpr ⟨?_,old.1⟩,?_⟩
  · rw [es]
    intro hit
    rcases List.mem_cons.mp hit with eq|hit
    · exact more.ne eq
    obtain ⟨e,mem,eq⟩ := List.mem_map.mp hit
    exact avoid e mem _ (by simp) eq
  · intro i hit
    rcases List.mem_cons.mp hit with rfl|hit
    · intro live
      rcases (st_.growth_.active _).mp live with eq|mem
      · omega
      · exact Nat.lt_irrefl _ (st_.limit _ mem)
    exact old.2 _ hit

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
