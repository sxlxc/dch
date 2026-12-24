module

public import DCH.Hull.ChartBucketRisePatchRecoverLabels
public import DCH.Hull.ChartBucketRisePatchStockRoute
import Mathlib.Tactic

/-! Read the refreshed resident page both as an ordinary numeric search directory and as the record-key sidecar for the next update. -/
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

open NavigationTraversal (Canonical)
open Patch (slotsFor)
open PageResidentMachine (item)

def physicalSlots (c : Config) (h : Rows 6) : Handles :=
  fun n => slotsFor (Locate.addr c n) (Arena.project h)

theorem mapped_tree (c : Config) (n : ℕ) (pg : Sentinels.Symbolic.Page (Tier n)) :
    Patch.mapped (Locate.addr c n) (Page.named c.tag (treeNamed c.tag n) pg)=
      Page.named c.tag (location c.page n) pg := by
  induction pg with
  | tip e =>
    simp [Patch.mapped,Patch.addressed,Page.named,Item.named,Carry.location,Locate.addr,Site.named]
  | fork _ _ _ _ _ _ il ir => simp only [Patch.mapped,Page.named,il,ir]

theorem canonical_tree {ok : Tier n → Prop} {pg : Sentinels.Symbolic.Page (Tier n)}
    (valid : Well n ok pg) (c : Config) :
    Canonical (Page.named c.tag (treeNamed c.tag n) pg) := by
  induction valid with
  | tip => exact .tip _
  | link _ _ il ir =>
    simpa only [Sentinels.Symbolic.Page.link,Page.named,Page.link,Page.low_named,Page.high_named] using
      Canonical.link il ir

structure DirectoryAt (c : Config) (h : Rows 6) (fb : Row) (n : ℕ) (t : Tier (n+1)) (hd side : ℕ) : Prop where
  numeric : ∃v root,h.lookup (c.page t.1)=some v ∧ v 0=.ptr root ∧
    BTree.Addressed.DirectoryMachine.Stored (fun e => Locate.addr c n e.data)
      (Arena.project h) (directory (tree c (n+1) t).2.dir) root
  historical : ∃hi,NavigationSidecar.At (Locate.addr c n) (physicalSlots c h n) fb c.tag (Arena.project h)
    (tree c (n+1) t).2 side (physicalSlots c h (n+1) (tree c (n+1) t)) hi
  edge : Held (Arena.project h) hd 3 (.ptr side)

theorem MountedRoom.directoryAt {ok : Tier n → Prop} {t : Tier (n+1)}
    (valid : Well n ok t.2.dir)
    (old : MountedRoom h fb c.tag (c.page t.1) hd (namedStore c c.page n t)) :
    ∃side,DirectoryAt c h fb n t hd side := by
  obtain ⟨f,pin,A,pg,head,arity,live,lay⟩ := old
  have canon := canonical_tree valid c
  unfold namedStore at lay
  simp only [Sentinels.Symbolic.RecordKeys.Store.named] at lay
  rw [←mapped_tree c n t.2.dir] at lay
  have typed := Patch.Foot.relabel canon lay
  have binding := typed.binding (fun _ _ rd => rd)
  have read := live.read
  rw [pg] at read
  obtain ⟨row,rd,eq⟩ := LeafPage.Numeric.physical read
  have current : physicalSlots c h (n+1) (tree c (n+1) t)=f.low := by
    apply Carry.low_eq
    change Carry.Low _ (c.page t.1) _
    exact ⟨f.header,f.side,⟨_,read,rfl⟩,live.header,⟨_,live.side,rfl⟩⟩
  refine ⟨f.side,⟨row,pin.root,rd,congrFun eq 0,binding.dir⟩,⟨f.high,?_⟩,head ▸ live.header⟩
  have view_ := live.toFace.sidecar binding
  rw [arity] at view_
  rw [current]
  exact view_

theorem Racked.directoryAt
    (made : Racked c m h fb height parent a)
    (old : Data c m h source fb first height parent a) :
    ∃side,DirectoryAt c (mask h (images c m)) fb (height+1) parent
      (m (c.page parent.1)).header side := by
  rw [←made.reserved.physical.header]
  exact made.mounted.directoryAt old.young

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
