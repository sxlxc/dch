module

public import DCH.Hull.ChartBucketRisePatchFitTerminal
import Mathlib.Tactic

/-! Reopen the live root and recover the indexed and historical views of the physical post-state. -/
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

theorem Display.reconstruct
    (ready : Display c m (mask h (images c m)) fb (height+1) nodeX w)
    (cached : Cached out.tree.extents (height+1) nodeX)
    (old : Archive c own m epoch q fb)
    (joint : Joint c.registry c.extra c.pages c.page c.point h epoch.db.links m)
    (pub : Public c h) (saved : LeafHeaders c m own h out)
    (all_ : ∀i,c.active i → i∈nodes (height+1) nodeX)
    (eq : out.tree.root=.live (height+1) nodeX)
    (same : out.db=epoch.db)
    (payload : Catalog c (frozen c m h) out fb) :
    let cfg := reopen c nodeX.1
    Archive cfg h m out (frozen cfg m h) fb ∧ Stream.Stable cfg h m out fb w := by
  let cfg := reopen c nodeX.1
  have clean := closed (c:=c) joint pub
  have safe : Closed cfg m (mask h (images c m)) := ⟨clean.allocated,clean.guarded,clean.shield⟩
  obtain ⟨route_,stable_⟩ := (ready.reopen_at nodeX.1).directories safe rfl eq
  have route : Routing cfg h m out := by
    obtain ⟨r,dir,keep,off⟩ := route_.rows
    exact ⟨⟨r,dir,fun _ _ rd => NavigationSpliceRepack.projected (mask_keep _ _) _ _ (keep _ _ rd),off⟩,
      route_.active⟩
  have stable : Stream.Stable cfg h m out fb w := by
    obtain ⟨d,idx,keep,off⟩ := stable_.footprint
    exact ⟨d,idx,fun _ _ rd => mask_keep _ _ _ _ (keep _ _ rd),off⟩
  refine ⟨⟨⟨route,?_,?_,?_,?_,?_⟩,?_,old.fallback,mask_keep _ _,?_,payload,?_⟩,stable⟩
  · rw [same];exact joint
  · rw [same];exact old.index.aligned
  · rw [same];exact old.index.valid
  · rw [same];exact old.index.distinct
  · rw [same];exact old.index.bound
  · rw [same];exact old.dense
  · rw [frozen,mask_keys];exact Finset.sdiff_disjoint
  · exact fun i active => ready.extent cached old joint pub saved (all_ i active)

theorem Begun.freeze
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (keep : Preserves source k) :
    Preserves source (frozen post b k) := by
  intro p row rd
  have free := Finset.disjoint_left.mp start_.stage.old.apart
    (Finmap.mem_of_lookup_eq_some (start_.stage.catalog _ _ rd))
  exact (lookup_mask _ free).trans (keep _ _ rd)

theorem InPlace.archive
    (done : InPlace c post m b own source epoch fb height nodeX yT layout_ x u.heap (mask dst.heap frame.keys))
    (made : FitReturn c post m b own frame source epoch fb height nodeX yT layout_ x before mid r u dst remaining)
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (logical : Packet.Current c epoch)
    (all_ : ∀i,c.active i → i∈epoch.tree.root.nodes)
    (ready : Display post b (mask (mask dst.heap frame.keys) (images post b)) fb (height+1) yT w) :
    let cfg := reopen post yT.1
    let heap := mask dst.heap frame.keys
    let out := Split.inserted c epoch x
    Archive cfg heap b out (frozen cfg b heap) fb ∧ Stream.Stable cfg heap b out fb w ∧
    Preserves source (frozen cfg b heap) ∧ dst.reg 45=cfg.root ∧ dst.reg 57=.nil ∧
    ∀i,cfg.active i → i∈out.tree.root.nodes := by
  have info := SymbolicPath.snapshot made start_ state logical
  have ret := made.symbolic start_ state
  have saved := done.leafHeaders info all_ start_.writable.active ready
  have covers := info.includes done.expansion.growth_ all_
  have keys := start_.freeze made.reclaimed.keys
  have book : Catalog post source (Split.inserted c epoch x) fb := by
    unfold Catalog
    rw [ret.db_,ret.bounds]
    exact start_.stage.keys_
  obtain ⟨index,stable⟩ := ready.reconstruct info.cached start_.stage.old done.flight.joint done.flight.public_
    saved covers info.root_ ret.db_ (book.mono keys)
  refine ⟨index,stable,keys,?_,made.ascended.log,?_⟩
  · have live : c.active yT.1 := by
      rw [←made.ascended.root_]
      have layers := state.layers
      cases height with
      | zero => rw [Layer] at layers;exact layers.2.2.active
      | succ n => rw [Layer] at layers;exact layers.2.2.1.active
    change dst.reg 45=.ptr (post.page yT.1)
    rw [start_.stage.g.address _ live]
    exact made.ascended.reg
  · rw [info.root_];exact covers

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
