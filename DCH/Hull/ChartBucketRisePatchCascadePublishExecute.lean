module

public import DCH.Hull.ChartBucketRisePatchCascadePublishCharge
public import DCH.Hull.ChartBucketRisePatchEndpoint
import Mathlib.Tactic

/-! The split pass reopens a command endpoint on exactly the same directory layout and the same resident descriptors. -/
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
def Previous (c P : Config) :=
  ∀i,c.active i → P.active i ∧ P.page i=c.page i ∧
    P.registry.nodes.address (.head i)=c.registry.nodes.address (.head i)

theorem prior_pages
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (done : Filed c post P m b b' epoch fb x height nodeX v dst frame source u.heap page hasRoot) (j : ℕ) :
    Previous c (reopen P j) := by
  have preserved {c P : Config} {m b : Fleet} {h k : Rows 6} {requested : List ℕ}
      (admit : Admissions epoch page c m h requested P b k) : Previous c P := by
    induction admit with
    | nil => exact fun _ hi => ⟨hi,rfl,rfl⟩
    | add _ step _ ih =>
      intro i hi
      obtain ⟨live,cell,header_⟩ := ih _ ((step.growth.active _).mpr (Or.inr hi))
      exact ⟨live,cell.trans (step.growth.address _ hi),header_.trans (step.growth.back _ hi)⟩
  intro i hi
  obtain ⟨live,cell,header_⟩ := preserved done.registry _ ((start_.stage.g.active _).mpr (Or.inr hi))
  exact ⟨live,cell.trans (start_.stage.g.address _ hi),header_.trans (start_.stage.g.back _ hi)⟩

def Placed (P : Config) (m : Fleet) (heap source : Rows 6) (epoch : Epoch) (fb : Row) :=
  ∃n t ids layout_ marks,
    StoredTree P m heap source epoch fb ids layout_ marks n t ∧ Assigned ids n t

theorem Queued.returned_edge
    (pub : Queued c P m b epoch x fb source frame own dst w)
    (pages : Placed P b (mask dst.heap frame.keys) source (Split.staged P epoch x) fb)
    (ret : Split.Log.Returned P epoch x (frozen P b (mask dst.heap frame.keys)) fb w
      (mask dst.heap frame.keys) (mask k frame.keys) b b') :
    ∃p∈P.pages,P.root=.ptr p ∧ ∃row,(mask k frame.keys).lookup (b' p).header=some row ∧ row 3=w := by
  obtain ⟨_,_,_,_,_,tree_,_⟩ := pages
  obtain ⟨p,ptr,_,_,rd,val⟩ := pub.edge
  obtain ⟨row_,read,rfl⟩ := LeafPage.Numeric.physical rd
  have member : p∈P.pages := by
    rw [Word.ptr.inj (ptr.symm.trans tree_.ready.ptr)]
    exact pub.archive.index.joint.allocated _ tree_.ready.layers.active
  obtain ⟨old,lk,_⟩ := (pub.archive.index.joint.fleet.slots _ member).header
  obtain rfl := Option.some.inj (read.symm.trans (mask_keep _ _ _ _ lk))
  obtain ⟨new,hit,_⟩ := (ret.step.joint.fleet.slots _ member).header
  have kept := ret.step.extents _ member
  rw [ret.step.headers] at hit
  rw [hit,lk] at kept
  refine ⟨p,member,ptr,new,?_,(congrArg Prod.fst (Option.some.inj kept)).trans val⟩
  rw [ret.step.headers];exact hit

theorem Queued.executed
    (pub : Queued c P m b epoch x fb source frame own dst w)
    (pages : Placed P b (mask dst.heap frame.keys) source (Split.staged P epoch x) fb)
    (old : Archive c (mask h frame.keys) m epoch (frozen c m (mask h frame.keys)) fb)
    (eq : mask h frame.keys=own)
    (previous : Previous c P)
    (keep : Preserves frame k) (lines : Retained P dst.heap k)
    (ret : Split.Log.Returned P epoch x (frozen P b (mask dst.heap frame.keys)) fb w
      (mask dst.heap frame.keys) (mask k frame.keys) b b') :
    Ancestor.Executed c P b' epoch x fb source frame h k w := by
  obtain ⟨now,preserve⟩ := widen ret.archive
  have prior : Retained c h dst.heap := by
    intro j live
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (line_live old.index live)
    have was := mask_keep _ _ _ _ rd
    rw [eq] at rd
    exact (mask_keep _ _ _ _ ((pub.retained j live).trans rd)).trans was.symm
  refine ⟨?_,pub.cont,prior.trans pub.cont lines,previous⟩
  rw [←Rise.sameInserted pub.cont]
  refine ⟨keep,now,ret.hierarchy,fun _ _ rd => preserve _ _ (pub.payload _ _ rd),
    pub.installed,pub.returned_edge pages ret,?_⟩
  obtain ⟨n,t,_,_,_,tree_,cover⟩ := pages
  have same : (Split.inserted P epoch x).tree=(Split.staged P epoch x).tree := rfl
  exact ⟨n,t,_,_,_,(tree_.renew (e':=P.extra) pub.archive ret.step
    (cover.housed tree_.ready.layers) pub.payload same).1,cover⟩

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
