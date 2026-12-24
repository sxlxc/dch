module

public import DCH.Hull.ChartBucketRisePatchCascadePublishLeafLabels
import Mathlib.Tactic

/-! The updated ledger contains precisely the internal labels, including the newly admitted pages. -/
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

theorem internal_label
    (ok : Tips g₀ first (height+1) nodeX)
    (lit : Lit post P h fb (height+1) nodeX)
    (mem : i∈nodes (height+1) nodeX)
    (impossible : post.active i → (i=first+1 ∨ (g₀ i).height=0) → False) :
    Internal i height nodeX := by
  induction height with
  | zero =>
    rcases List.mem_cons.mp mem with hit|mem
    · exact hit
    obtain ⟨e,he,hit⟩ := List.mem_flatMap.mp mem
    have eq : i=e.data.1 := List.mem_singleton.mp hit
    obtain ⟨_,seat⟩ : ∃j,Seat post h fb e.data j := lit.2 e he
    subst i
    exact (impossible seat.live (ok e he)).elim
  | succ n ih =>
    rcases List.mem_cons.mp mem with hit|mem
    · exact Or.inl hit
    obtain ⟨e,he,hit⟩ := List.mem_flatMap.mp mem
    exact Or.inr ⟨e,he,ih (ok _ he) (lit.2 _ he) hit⟩

set_option maxRecDepth 4096 in
theorem install
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (done : Filed c post P m b b' epoch fb x height nodeX v dst frame source u.heap page hasRoot)
    (tree_ : StoredTree c m own source epoch fb ids layout_ marks height nodeX)
    (covered : Assigned ids height nodeX)
    (large : 256≤c.exponent) (logical : Packet.Current c epoch)
    (root_ : (Split.staged c epoch x).tree.root=.live (n+1) v₀)
    (ready : Tips epoch.tree.extents epoch.tree.fresh (n+1) v₀)
    (ledger_ : Ledger post P b b' v.heap frame source labels layout' marks')
    (names_ : ∀j,j∈labels ↔ j∈ids ∨ j∈jobs epoch.tree.fresh hasRoot (logs c epoch x height nodeX))
    (member : Member labels n v₀)
    (sc : (nodes (n+1) v₀).Nodup →
      Scaffold post P b' (mask v.heap frame.keys) fb labels layout' marks' true n v₀) :
    Installed c post m b epoch fb x height nodeX dst frame source u.heap := by
  obtain ⟨level,t,staged⟩ := snapshot start_ done tree_ large logical
  have eq := staged.root_.symm.trans root_
  obtain rfl := Nat.succ.inj (Sentinels.Symbolic.Root.live.inj eq).1
  obtain rfl := eq_of_heq (Sentinels.Symbolic.Root.live.inj eq).2
  have rel : Inclusion post P := ⟨done.registry.same_tag,fun j hit =>
    ⟨(done.registry.active _).mpr (.inr hit),done.registry.previous _ hit⟩⟩
  have built := sc staged.unique
  have shown := built.lit member ledger_.active rel
  refine Arrangement.complete start_ done tree_ large logical root_
    ⟨ledger_,fun j hit => (names_ _).mpr (.inr hit),member,?_,built⟩
  intro j hit
  apply internal_label ready shown (staged.covers _ (ledger_.active _ hit))
  intro active low
  rcases (names_ _).mp hit with old|new_
  · have bound := tree_.ready.limit _ (tree_.zones.active j old)
    exact low.elim (by omega) (old_height tree_.ready.layers.cached (covered _ old))
  exact done.staged.unused.2 _ new_ active

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
