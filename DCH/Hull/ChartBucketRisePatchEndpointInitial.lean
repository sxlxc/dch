module

public import DCH.Hull.ChartBucketRisePatchEndpoint
import Mathlib.Tactic

/-! The usual one-page input and the generalized mutable hierarchy agree at the first nonempty root. -/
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

variable {N M : ℕ} {rs : List Sentinels.Symbolic.Report} {ticket : Point→ℕ}
    {ids : Finset ℕ} {layout_ : ℕ→Layout} {marks : ℕ→ℕ}
    {before : Seek.Full} {extra : Fin 16→Word} {dst' : Up.Wide}
local notation "ξ" => NavigationRoute.port
open Perturb Filter

/-- No promoted root, synchronized internal directory or separate endpoint derivation
    is needed to enter the arbitrary-height editor from its initial page. -/
theorem Endpoint.initial
    (old : Framed c m h frame epoch fb source z a w)
    (valid : Checked c epoch z)
    (clear : ∀i,marker (mask h frame.keys) a.descriptor=some (.ptr i) → i∉source.keys)
    (active : ∀i,c.active i → i∈epoch.tree.root.nodes) :
    Endpoint c m h frame epoch fb source w := by
  have start := old.edit
  refine ⟨old.keeps,start.archive,start.stable,start.payload,start.keys_,?_,?_⟩
  · obtain ⟨_,hit,ptr⟩ := start.edge
    obtain ⟨row,rd,rfl⟩ := LeafPage.Numeric.physical hit
    rw [start.header] at rd
    exact ⟨_,start.archive.index.joint.allocated _ start.active,start.ptr,row,rd,ptr⟩
  have ready := from_ready start valid
  have member := ready.layers
  rw [Layer] at member
  obtain ⟨j,ptr,_⟩ := marking start.contents
  have entry := Reserved.zoneEntry member.2.2.reserved start.active start.archive.index.joint
    ptr start.tab.keys (clear _ ptr)
  refine ⟨0,z,{z.1},fun _ => a,fun _ => j,⟨ready,Zoning.of_entries ?_ ?_,?_,active⟩,?_⟩
  · intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    exact entry
  · intro i hi k hk ne
    exact (ne ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hk).symm)).elim
  · rw [Standing]
    have empty : outsideZones c (fun _ => a) (fun _ => j) {z.1} z.1=∅ := by
      simp [outsideZones,zoneSet]
    rw [empty,mask_empty];exact member.2.2
  · intro i hi
    exact Finset.mem_singleton.mp hi

theorem StoredTree.coverage
    (old : StoredTree c m h source epoch fb ids layout_ marks 0 z) :
    let a := layout_ z.1
    Coverage c (masked a (c.page z.1) h (images c m)) epoch fb z.1 := by
  have layer := old.ready.layers
  rw [Layer] at layer
  intro a i hi ne
  have mem := old.active _ hi
  rw [old.ready.root_] at mem
  have off : i∈z.2.dir.items.flatMap (fun e => Sentinels.Symbolic.nodes 0 e.data) :=
    (List.mem_cons.mp mem).resolve_left ne
  obtain ⟨e,hit,low⟩ := List.mem_flatMap.mp off
  have eq : i=e.data.1 := List.mem_singleton.mp low
  have valid := well_item layer.2.1.members hit
  have seen : Item.named c.tag (treeNamed c.tag 0) e∈PageCollectMachine.items (store c z).dir := by
    change _∈PageCollectMachine.items (Page.named c.tag (treeNamed c.tag 0) z.2.dir)
    rw [items_named]
    exact List.mem_map_of_mem hit
  obtain ⟨_,_,y,shape,seat,_⟩ := aligned layer.2.2.align seen
  have same : PairPage.name c y=PairPage.name c e.data := congrArg Item.data shape.symm
  exact ⟨e.data,_,eq,seat_named seat same,by rw [eq];exact valid.1⟩

theorem Endpoint.flat (old : Endpoint c m h frame epoch fb source w)
    (root_ : epoch.tree.root=.live 1 z) :
    ∃a,Framed c m h frame epoch fb source z a w ∧ Checked c epoch z ∧
      (∀i,marker (mask h frame.keys) a.descriptor=some (.ptr i) → i∉source.keys) ∧
      ∀i,c.active i → i∈epoch.tree.root.nodes := by
  obtain ⟨n,t,ids,layout_,marks,state,_⟩ := old.pages
  have same := state.ready.root_.symm.trans root_
  have eq := (Sentinels.Symbolic.Root.live.inj same).1
  obtain rfl := Nat.succ.inj eq
  obtain rfl := eq_of_heq (Sentinels.Symbolic.Root.live.inj same).2
  have layer := state.ready.layers
  rw [Layer] at layer
  have tab := layer.2.2
  have cell := tab.reserved.physical
  refine ⟨layout_ t.1,⟨old.keep,state.ready.root_,state.ready.ptr,old.archive,old.stable,?_,
      state.ready.public_,tab.table,cell.contents,cell.header,tab.reserved.private_,
      state.coverage,tab.align,tab.reserved.tip,old.keys_,old.payload⟩,layer.2.1,?_,state.active⟩
  · obtain ⟨p,_,ptr,row,rd,nav⟩ := old.edge
    obtain rfl := Word.ptr.inj (ptr.symm.trans state.ready.ptr)
    rw [cell.header]
    exact ⟨_,LeafPage.data rd,nav⟩
  · intro i hit
    obtain rfl := Word.ptr.inj (Option.some.inj (hit.symm.trans (state.zones.mark _ layer.1)))
    exact Finset.disjoint_left.mp state.zones.payload (one_zone layer.1 (Finset.mem_insert_self ..))

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
