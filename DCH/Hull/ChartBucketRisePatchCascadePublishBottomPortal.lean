module

public import DCH.Hull.ChartBucketRisePatchCascadePublishPortal
import Mathlib.Tactic

/-! A bottom directory retains the canonical child slots even across new page admissions. -/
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

theorem screen_portal (rel : Inclusion post P)
    (look : Screen (Locate.addr post 0) f fb post.tag (Arena.project h) (P.page z.1) (store post z))
    (kids : Children post h fb z f) :
    ∃hd,Portal P h fb 0 z hd := by
  obtain ⟨rt,side,low,high,header,head,field,edge,raw,nav⟩ := look.view_
  refine ⟨header,field,?_⟩
  intro k keep _
  have same : store P z=store post z := by simp only [store,tree,rel.tag]
  have addresses (e) (he : e∈PageCollectMachine.items (store post z).dir) :
      Locate.addr P 0 e.data=Locate.addr post 0 e.data := by
    obtain ⟨y,rfl,res⟩ := kids e he
    exact (rel.prior _ res.live).2
  have slots (e) (mem : e∈PageCollectMachine.items (store post z).dir) :
      f e.data=physicalSlots P k 0 e.data := by
    obtain ⟨y,rfl,seat⟩ := kids _ mem
    obtain ⟨a,b,_,one,two,three,_⟩ := ((seat.tip (Locate.addr post 0) f rfl rfl).mono keep).get
    have eq := Carry.low_eq ⟨a,b,one,two,three⟩
    change _=Carry.slot (Arena.project k) (P.page y.1)
    rw [(rel.prior _ seat.live).2]
    exact eq.symm
  obtain ⟨row,read,ptr⟩ := head.mono keep
  obtain ⟨v,rd,eq⟩ := LeafPage.Numeric.physical read
  have raw' := ordinary_names addresses (BTree.Addressed.DirectoryMachine.Stored.mono keep raw)
  have view_ := side_names addresses (nav.mono keep)
  have portal := edge.mono keep
  obtain ⟨i,d,key,found,seek,low_,high_,edge_,valid⟩ := view_.get
  have own_ : physicalSlots P k 1 (tree P 1 z)=low :=
    Carry.low_eq ⟨_,_,field.mono keep,portal,⟨_,found,rfl⟩⟩
  refine ⟨side,?_,?_,portal⟩
  · change ∃v root,k.lookup _=some v ∧ v 0=.ptr root ∧
      BTree.Addressed.DirectoryMachine.Stored (fun e => Locate.addr P 0 e.data)
        (Arena.project k) (directory (store P z).dir) root
    rw [same]
    exact ⟨v,rt,rd,(congrFun eq 0).trans ptr,raw'⟩
  · change ∃hi,NavigationSidecar.At (Locate.addr P 0) (physicalSlots P k 0) fb P.tag
      (Arena.project k) (store P z) side _ hi
    rw [own_,same,rel.tag]
    exact ⟨high,i,d,key,found,seek_slots seek slots,low_,high_,edge_,valid⟩

theorem seated (kids : Children post h fb z f) :
    ∀e∈z.2.dir.items,∃j,Seat post h fb e.data j := by
  intro e mem
  have seen : Item.named post.tag (treeNamed post.tag 0) e ∈ PageCollectMachine.items (store post z).dir := by
    change _∈PageCollectMachine.items (Page.named post.tag (treeNamed post.tag 0) z.2.dir)
    rw [items_named];exact List.mem_map_of_mem mem
  obtain ⟨y,eq,seat⟩ := kids _ seen
  have same : PairPage.name post y=PairPage.name post e.data := congrArg Item.data eq.symm
  exact ⟨_,seat_named seat same⟩

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
