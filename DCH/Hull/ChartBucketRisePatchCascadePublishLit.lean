module

public import DCH.Hull.ChartBucketRisePatchCascadePublishTip
import Mathlib.Tactic

/-! Transport a projected directory through the admission of other pages. Only the registry links on the full rows may change. -/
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
structure ShelfAt (P : Config) (h : Rows 6) (fb : Row) (n : ℕ) (t : Tier (n+1)) : Prop where
  live : P.active t.1
  read : ∃hd,Held (Arena.project h) (P.page t.1) 1 (.ptr hd) ∧
    ∀{k : Rows 6},Kept (Arena.project h) (Arena.project k) → Well n (fun _ => True) t.2.dir →
      ∃side,DirectoryAt P k fb n t hd side

theorem ShelfAt.mounted
    (active : P.active v₀.1)
    (room : MountedRoom h fb P.tag (P.page v₀.1) hd (namedStore P P.page n v₀)) :
    ShelfAt P h fb n v₀ := by
  refine ⟨active,hd,?_,fun keep valid => (room.more keep).directoryAt valid⟩
  obtain ⟨f,_,_,eq,head,_,mounted,_⟩ := room
  rw [←eq,←head]
  exact ⟨_,mounted.read,rfl⟩

theorem ShelfAt.mono
    (ok : ShelfAt P h fb n v₀) (keep : Kept (Arena.project h) (Arena.project k)) :
    ShelfAt P k fb n v₀ := by
  obtain ⟨active,hd,path,read⟩ := ok
  exact ⟨active,hd,path.mono keep,
    fun later => read (fun i r rd => later _ _ (keep i r rd))⟩

def Lit (post P : Config) (h : Rows 6) (fb : Row) : (n : ℕ) → Tier n → Prop
  | 0,y => ∃j,Seat post h fb y j
  | n+1,t => ShelfAt P h fb n t ∧ ∀e∈t.2.dir.items,Lit post P h fb n e.data

theorem Lit.mono (ok : Lit post P h fb n t) (keep : Preserves h k) :
    Lit post P k fb n t := by
  induction n with
  | zero =>
    obtain ⟨j,seat⟩ := ok
    exact ⟨j,seat.mono keep⟩
  | succ n ih =>
    rw [Lit] at ok ⊢
    exact ⟨ok.1.mono (NavigationSpliceRepack.projected keep),fun _ mem => ih (ok.2 _ mem)⟩

theorem ShelfAt.publish
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (done : Filed c post P m b b' epoch fb x height nodeX v dst frame source u.heap page hasRoot)
    (tree_ : StoredTree c m own source epoch fb ids layout_ marks height nodeX)
    (shelf_ : ShelfAt P (mask (mask v.heap frame.keys) (images post b)) fb n v₀)
    (good : Well n G v₀.2.dir) :
    let h := mask (mask dst.heap frame.keys) (images P b')
    LinkedHead P h v₀.1 ∧ ∃side,DirectoryAt P h fb n v₀ (b' (P.page v₀.1)).header side := by
  obtain ⟨live,hd,path,read⟩ := shelf_
  have keep := view_keep done.registry frame
  have head := linked start_ done tree_ _ live
  obtain ⟨r,rd,ptr⟩ := path.mono keep
  obtain ⟨s,lk,_⟩ := head.2
  obtain rfl := Option.some.inj (rd.symm.trans (LeafPage.data lk))
  have header := fleet_headers done.stored.joint (mask_keep _ _) _ live _ lk
  have eq : (b' (P.page v₀.1)).header=hd := Word.ptr.inj (header.symm.trans ptr)
  rw [eq]
  exact ⟨head,read keep (good.weaken (fun _ _ => trivial))⟩

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
