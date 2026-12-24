module

public import DCH.Hull.ChartBucketRisePatchDisplayStable
import Mathlib.Tactic

/-! Convert a physically rebuilt bottom page to the common height-independent representation by resolving its real low-cut slots. -/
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

theorem seek_slots {α : Type} {addr old_ new_ : α→ℕ} {tag : Point→ℕ} {pg : Page α}
    (stored : PageSeekMachine.Stored addr old_ fb tag base pg i d w)
    (same : ∀e∈PageCollectMachine.items pg,old_ e.data=new_ e.data) :
    PageSeekMachine.Stored addr new_ fb tag base pg i d w := by
  induction stored with
  | tip rd raw valid ref =>
    have eq := same _ List.mem_cons_self
    rw [eq] at rd raw
    exact .tip rd raw valid ref
  | fork cut valid rd ref _ _ il ir =>
    exact .fork cut valid rd ref (il (fun e mem => same e (List.mem_append_left _ mem)))
      (ir (fun e mem => same e (List.mem_append_right _ mem)))

theorem seat_named {y' : Child} (seat : Seat c h fb y j)
    (same : PairPage.name c y=PairPage.name c y') :
    Seat c h fb y' j := by
  have id_ : y.1=y'.1 := congrArg (fun u : Named => u.1) same
  have payload : Key.named c.tag y.2=Key.named c.tag y'.2 := congrArg (fun u : Named => u.2) same
  refine ⟨by rw [←id_];exact seat.live,by rw [←id_];exact seat.page,?_,seat.use.closed⟩
  intro α addr slots arg page_ slot_
  rw [←payload]
  exact seat.use.bound addr slots arg (by rw [id_];exact page_) slot_

theorem display_root
    (data : ResidentRoot c m h fb z f side left_ right_)
    (active : c.active z.1)
    (head : Held (Arena.project h) (c.page z.1) 1 (.ptr (m (c.page z.1)).header)) :
    Display c m h fb 1 z (.ptr side) := by
  obtain ⟨v,root,rd,ptr,link,dir⟩ := data.link
  have match_ (e) (mem : e∈PageCollectMachine.items (store c z).dir) :
      f e.data=physicalSlots c h 0 e.data := by
    obtain ⟨_,rfl,seat⟩ := data.children e mem
    exact (seat_slot seat).symm
  rw [Display]
  refine ⟨⟨active,v,rd,link⟩,⟨side,rfl,⟨v,root,rd,ptr,dir⟩,?_,data.base⟩,?_⟩
  · obtain ⟨i,d,key,found,seek,low,high,edge,valid⟩ := data.nav.get
    have own_ : physicalSlots c h 1 (tree c 1 z)=left_ :=
      Carry.low_eq ⟨_,_,head,data.base,⟨_,found,rfl⟩⟩
    rw [own_]
    exact ⟨right_,i,d,key,found,seek_slots seek match_,low,high,edge,valid⟩
  · intro e mem
    have seen : Item.named c.tag (treeNamed c.tag 0) e ∈ PageCollectMachine.items (store c z).dir := by
      change _∈PageCollectMachine.items (Page.named c.tag (treeNamed c.tag 0) z.2.dir)
      rw [items_named];exact List.mem_map_of_mem mem
    obtain ⟨y,eq,seat⟩ := data.children _ seen
    have link_ : PairPage.name c y=PairPage.name c e.data := congrArg Item.data eq.symm
    exact ⟨.nil,display_tip (seat_named seat link_)⟩

theorem display_bottom
    (data : ResidentRoot c m (mask h (images c m)) fb z f side left_ right_)
    (active : c.active z.1)
    (joint : Joint c.registry c.extra c.pages c.page c.point h db.links m) :
    Display c m (mask h (images c m)) fb 1 z (.ptr side) := by
  have live := joint.allocated _ active
  obtain ⟨v,rd,ptr,_⟩ := (joint.fleet.slots _ live).ports
  have off : c.page z.1∉images c m := fun hit => (images_off joint hit live).1 rfl
  apply display_root data active
  exact ⟨_,LeafPage.data ((lookup_mask _ off).trans rd),ptr⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
