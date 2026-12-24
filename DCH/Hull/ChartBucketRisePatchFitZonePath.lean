module

public import DCH.Hull.ChartBucketRisePatchFitZoneSide
import Mathlib.Tactic

/-! Assemble the preserved sibling forests and each physical ancestor repair into a new page-local representation. -/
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

def Leeway (c : Config) (ids : Finset ℕ) (layout_ : ℕ→Layout) (marks : ℕ→ℕ) (x : Leaf)
    (A : Finset ℕ) : (height : ℕ) → Tier (height+1) → Prop
  | 0,_ => True
  | n+1,t =>
    let z := Carry.child c x (n+1) t
    (∀e∈t.2.dir.items,e.data.1≠z.1 → OffBranch c ids layout_ marks A n e.data) ∧
    Leeway c ids layout_ marks x A n z

theorem OwnedTree.space_
    (old : OwnedTree c m own source epoch fb ids layout_ marks height nodeX)
    (design : Zoning c m own source ids layout_ marks)
    (apart : OffBranch c ids layout_ marks above height nodeX) (x : Leaf) :
    Leeway c ids layout_ marks x (footprintAt c layout_ marks x height nodeX above) height nodeX := by
  induction height generalizing above with
  | zero => exact trivial
  | succ n ih =>
    have layer := old.layout
    rw [Layer] at layer
    have chosen := (focus_item c x layer.2.2.2 []).1
    exact ⟨fun _ mem ne => old.safe_peer design apart mem ne,
      ih (old.child chosen) (apart.child design old.clean.unique chosen layer.1)⟩

theorem Restored.reconnect
    (walk : Restored c m fb k source epoch.tree.fresh layout_ x n₀ origin updated height nodeX yT)
    (old : OwnedTree c m own source epoch fb ids layout_ marks height nodeX)
    (clear : Leeway c ids layout_ marks x A height nodeX)
    (mv : MovedZones c post m own source ids layout_ marks j a)
    (ext : Expanded c post m b own k epoch.tree.fresh epoch.db)
    (joint : Joint c.registry c.extra c.pages c.page c.point own epoch.db.links m)
    (design : Zoning post b k source ids (Function.update layout_ j a) marks)
    (selected : (epoch.tree.extents j).height=1)
    (blocked : c.page j∈A)
    (keep : Preserves (mask own A) k) :
    let pages := BuiltIn post b k source fb ids (Function.update layout_ j a) marks
    OwnedTree c m own source epoch fb ids layout_ marks n₀ origin ∧
    Leeway c ids layout_ marks x A n₀ origin ∧
    (pages n₀ updated → pages height yT) := by
  induction walk with
  | root => exact ⟨old,clear,id⟩
  | @up n height parent z t y _ active data _ ih =>
    obtain ⟨prior_,safe_,upper⟩ := ih old clear
    have layer := prior_.layout
    rw [Layer] at layer
    rw [Leeway] at safe_
    have picked := (focus_item c x layer.2.2.2 []).1
    refine ⟨prior_.child picked,safe_.2,fun next => upper ?_⟩
    have ne : parent.1≠j := by
      intro eq
      rw [←eq,layer.2.1] at selected
      change n+2=1 at selected
      omega
    have current := ext.racked (parent:=updatedParent c x n parent z) prior_.layout.stored data active
    rw [BuiltIn,Function.update_of_ne (show (updatedParent c x n parent z).1≠j from ne)]
    refine ⟨⟨current.room,.inl current.mounted⟩,?_⟩
    obtain ⟨_,prev,_,others⟩ := SymbolicPath.contexts_nodes c x (parent:=parent) layer.2.2.2 z
    have dis := (List.nodup_cons.mp (prev.nodup_iff.mp prior_.clean.unique)).2.disjoint
    intro e he
    rcases others _ he with rfl|⟨seen,belongs⟩
    · exact next
    have sibling : e.data.1≠(Carry.child c x (n+1) parent).1 :=
      fun eq => dis List.mem_cons_self (eq ▸ belongs e.data.1 List.mem_cons_self)
    exact (prior_.child seen).unedited (prior_.stored_child seen) mv ext joint design blocked keep (safe_.1 _ seen sibling)

theorem BuiltIn.reopen_at
    (old : BuiltIn c m h source fb ids layout_ marks height nodeX)
    (j : ℕ) : BuiltIn (reopen c j) m h source fb ids layout_ marks height nodeX := by
  induction height with
  | zero =>
    rw [BuiltIn] at old ⊢
    obtain ⟨tab,⟨_,shown⟩,bound⟩ := old
    exact ⟨writable_reopen tab j,⟨_,shown.reopen_at j⟩,bound⟩
  | succ n ih =>
    rw [BuiltIn] at old ⊢
    exact ⟨old.1,fun _ he => ih (old.2 _ he)⟩

theorem Zoning.reopen_at
    (old : Zoning c m h source ids layout_ marks)
    (j : ℕ) : Zoning (reopen c j) m h source ids layout_ marks :=
  ⟨old.active,old.mark,old.live,old.split,old.secondary,old.payload⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
