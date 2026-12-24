module

public import DCH.Hull.ChartBucketRisePatchDisplayRoot
import Mathlib.Tactic

/-! Recover physical extent records for every height from the actual resident sidecars. Leaf pages only need preservation of their header's sidecar word. -/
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
open Patch (slotsFor mapped)
open PageResidentMachine (item)

variable {tX : Tier n}

theorem DirectoryAt.site {t : Tier (n+1)}
    (page : DirectoryAt c h fb n t hd side)
    (safe : Closed c m h) :
    Enrol.Extent c.tag h (mask h (c.area m)) fb hd (Sentinels.Symbolic.self (n+1) t) := by
  obtain ⟨base_,rd,ptr⟩ := page.edge
  obtain ⟨v,read,rfl⟩ := LeafPage.Numeric.physical rd
  obtain ⟨hi,idx,_,_,lk,_,lower,upper,_,lv,uv⟩ := page.historical
  have op := safe.shield
  let low := physicalSlots c h (n+1) (tree c (n+1) t)
  have side_ : (Arena.project (F:=4) (mask h (c.area m))).lookup side=some
      (BTree.Addressed.DirectoryMachine.row (.ptr idx) (.scalar ((tree c (n+1) t).2.arity:ℝ)) (.ptr low) (.ptr hi)) := by
    rw [mask_project];exact op.second lk rfl
  obtain ⟨w,look,eq⟩ := LeafPage.Numeric.physical side_
  unfold Enrol.Extent
  rw [←self_named]
  refine ⟨v,side,w,low,hi,read,ptr,look,congrFun eq 2,congrFun eq 3,⟨?_,lv⟩,⟨?_,uv⟩⟩
  · rw [mask_project];exact op.cut lower
  · rw [mask_project];exact op.cut upper

def sideWord (h : Rows 6) (i : ℕ) := (h.lookup i).map (fun v => v 3)

theorem leaf_site
    (archive : Archive c own m epoch q fb)
    (seat : Seat c (mask h (images c m)) fb y j)
    (joint : Joint c.registry c.extra c.pages c.page c.point h epoch.db.links m)
    (pub : Public c h)
    (same : sideWord h (m (c.page y.1)).header=sideWord own (m (c.page y.1)).header) :
    Enrol.Extent c.tag h (frozen c m h) fb (m (c.page y.1)).header (Sentinels.Symbolic.self 0 y) := by
  obtain ⟨p,e,row,l,b,hd,edge,hit,_⟩ := archive.limits _ seat.live
  obtain ⟨page_,rd,addr,_⟩ := (joint.fleet.slots _ (joint.allocated _ seat.live)).ports
  obtain ⟨a,s,t,⟨_,read,top⟩,⟨_,head,ptr⟩,⟨_,lhs,low⟩,⟨_,rhs,high⟩,lo,hi,lvalid,hvalid⟩ :=
    (seat.tip (Locate.addr c 0) (fun _ => j) rfl rfl).get
  have pass := NavigationSpliceRepack.projected (mask_keep h (images c m))
  obtain rfl := Option.some.inj ((pass _ _ read).symm.trans (LeafPage.data rd))
  have eq : a=(m (c.page y.1)).header := Word.ptr.inj (top.symm.trans addr)
  subst a
  obtain ⟨v,lookup,v_eq⟩ := LeafPage.Numeric.physical (pass _ _ head)
  have edge_ : v 3=.ptr s := (congrFun v_eq 3).trans ptr
  rw [sideWord,sideWord,lookup,hd,Option.map_some,Option.map_some,edge_,edge] at same
  obtain rfl := Word.ptr.inj (Option.some.inj same)
  obtain rfl := Option.some.inj (lhs.symm.trans rhs)
  have off := Finset.disjoint_left.mp archive.apart (Finmap.mem_of_lookup_eq_some hit)
  obtain ⟨w,kept,rfl⟩ := LeafPage.Numeric.physical (pass _ _ lhs)
  have clean : (frozen c m h).lookup s=some w := (lookup_mask _ off).trans kept
  have op := (closed (c:=c) joint pub).shield
  have view_ : frozen c m h=mask (mask h (images c m)) (c.area m) :=
    (mask_twice (images_inside c m) h).symm
  refine ⟨v,s,w,j,t,lookup,edge_,clean,low,high,⟨?_,lvalid⟩,⟨?_,hvalid⟩⟩
  · rw [view_,mask_project];exact op.cut lo
  · rw [view_,mask_project];exact op.cut hi

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
