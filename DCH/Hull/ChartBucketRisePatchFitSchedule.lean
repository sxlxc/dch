module

public import DCH.Hull.ChartBucketRisePatchFitZoneAccess
import Mathlib.Tactic

/-! The ancestor mask is determined before execution. Its union with the edited page excludes all off-path subtrees. -/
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

variable {r' : Splice} {B : Finset ℕ}

open Sentinels.Symbolic (nodes powers)
open SymbolicPath (Snapshot)
variable {tX : Tier n} {yT : Tier (height+1)}

variable {marks : ℕ→ℕ} {st : Sentinels.Symbolic.RecordKeys.Store ℕ} {tag : Point→ℕ}
open NavigationSpliceRepack (hide)
open PageResidentMachine (item)

def ancestors (c : Config) (layout_ : ℕ→Layout) (marks : ℕ→ℕ) (x : Leaf) :
    (height : ℕ) → Tier (height+1) → Finset ℕ → Finset ℕ
  | 0,_,above => above
  | n+1,t,above =>
    ancestors c layout_ marks x n (Carry.child c x (n+1) t) (zone c layout_ marks t.1∪above)

def footprintAt (c : Config) (layout_ : ℕ→Layout) (marks : ℕ→ℕ) (x : Leaf)
    (height : ℕ) (t : Tier (height+1)) (above : Finset ℕ) :=
  touched c layout_ (bottom c x height t) (ancestors c layout_ marks x height t above)

theorem OwnedTree.budget
    (old : OwnedTree c m h source epoch fb ids layout_ marks height nodeX) (x : Leaf) (above : Finset ℕ) :
    footprintAt c layout_ marks x height nodeX above⊆branchZones c layout_ marks ids height nodeX∪above := by
  induction height generalizing above with
  | zero =>
    have layer := old.layout
    rw [Layer] at layer
    exact Finset.union_subset_union (fun _ hit => zone_inside layer.1 (Finset.mem_insert_of_mem hit))
      (Finset.Subset.refl _)
  | succ n ih =>
    have layer := old.layout
    rw [Layer] at layer
    have mem := (focus_item c x layer.2.2.2 []).1
    apply (ih (old.child mem) (zone c layout_ marks nodeX.1∪above)).trans
    exact Finset.union_subset ((branch_below mem).trans Finset.subset_union_left)
      (Finset.union_subset_union (zone_inside layer.1) (Finset.Subset.refl _))

theorem SymbolicPath.Clean.excludes {e : Sentinels.Symbolic.Item (Tier (height+1))}
    (old : SymbolicPath.Clean epoch (height+1) parent)
    (mem : e∈parent.2.dir.items) (ne : e.data.1≠(Carry.child c x (height+1) parent).1) :
    List.Disjoint (nodes (height+1) (Carry.child c x (height+1) parent)) (nodes (height+1) e.data) := by
  have cached := old.cached
  rw [Cached] at cached
  obtain ⟨ls,rs,parts,_⟩ := SymbolicPath.contexts c x (t:=parent) cached.2
  let z := Carry.child c x (height+1) parent
  have unique := old.unique
  rw [nodes,parts] at unique
  rw [parts] at mem
  have dis := ((SymbolicPath.cluster_middle ls rs z).nodup_iff.mp (List.nodup_cons.mp unique).2).disjoint
  have member : e∈ls++rs := by
    rcases List.mem_append.mp mem with left|other
    · exact List.mem_append_left _ left
    rcases List.mem_cons.mp other with rfl|right
    · exact False.elim (ne rfl)
    · exact List.mem_append_right _ right
  exact fun _ l r => dis l (List.mem_flatMap.mpr ⟨_,member,r⟩)

theorem OwnedTree.safe_peer {e : Sentinels.Symbolic.Item (Tier (height+1))}
    (old : OwnedTree c m h source epoch fb ids layout_ marks (height+1) parent)
    (design : Zoning c m h source ids layout_ marks)
    (apart : OffBranch c ids layout_ marks above (height+1) parent)
    (mem : e∈parent.2.dir.items)
    (ne : e.data.1≠(Carry.child c x (height+1) parent).1) :
    OffBranch c ids layout_ marks (footprintAt c layout_ marks x (height+1) parent above) height e.data := by
  have layer := old.layout
  rw [Layer] at layer
  have chosen := (focus_item c x layer.2.2.2 []).1
  have dis := old.clean.excludes mem ne
  have safe := apart.child design old.clean.unique mem layer.1
  have free : Disjoint (branchZones c layout_ marks ids height (Carry.child c x (height+1) parent))
      (branchZones c layout_ marks ids height e.data) :=
    design.apart (fun _ hx hy => dis (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy))
  have sub := (old.child chosen).budget x (zone c layout_ marks parent.1∪above)
  exact ⟨sub.trans (Finset.union_subset branch_subset safe.covered),
    (Finset.disjoint_union_left.mpr ⟨free,safe.off⟩).mono_left sub⟩

theorem OwnedTree.protect
    (old : OwnedTree c m h source epoch fb ids layout_ marks height nodeX)
    (design : Zoning c m h source ids layout_ marks)
    (joint : Joint c.registry c.extra c.pages c.page c.point h epoch.db.links m)
    (apart : OffBranch c ids layout_ marks above height nodeX) (x : Leaf) :
    let remaining := ancestors c layout_ marks x height nodeX above
    Quiet c m h fb x layout_ height nodeX remaining ∧
      Resting c m h source epoch fb ids layout_ x height nodeX remaining := by
  induction height generalizing above with
  | zero => exact ⟨trivial,trivial⟩
  | succ n ih =>
    have layer := old.layout
    rw [Layer] at layer
    have picked := (focus_item c x layer.2.2.2 []).1
    have rest := ih (old.child picked) (apart.child design old.clean.unique picked layer.1)
    have ready (e) (mem : e∈nodeX.2.dir.items)
        (ne : e.data.1≠(Carry.child c x (n+1) nodeX).1) :=
      (old.child mem).isolate (old.stored_child mem) design joint (old.safe_peer design apart mem ne)
    refine ⟨⟨?_,rest.1⟩,⟨?_,rest.2⟩⟩
    · intro e he ne
      have shown := (ready e he ne).display
      rw [mask_union] at shown
      exact shown
    · exact fun e he ne => (ready e he ne).layer

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
