module

public import DCH.Hull.ChartBucketRisePatchReload
import Mathlib.Tactic

/-! A common view of all physical heights. All low-cut handles are recovered from the resident page and its sidecar. -/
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

def LinkedHead (c : Config) (h : Rows 6) (j : ℕ) :=
  c.active j ∧ ∃v,h.lookup (c.page j)=some v ∧ v 4=.ptr (c.registry.nodes.address (.head j))

def Display (c : Config) (m : Fleet) (h : Rows 6) (fb : Row) :
    (n : ℕ) → Tier n → Word → Prop
  | 0,z,w => w=.nil ∧ Seat c h fb z (physicalSlots c h 0 (tree c 0 z))
  | n+1,t,w =>
    LinkedHead c h t.1 ∧
      (∃side,w=.ptr side ∧ DirectoryAt c h fb n t (m (c.page t.1)).header side) ∧
      ∀e∈t.2.dir.items,∃w,Display c m h fb n e.data w

theorem seat_slot (seat : Seat c h fb y j) :
    physicalSlots c h 0 (tree c 0 y)=j := by
  obtain ⟨a,b,_,one,two,three,_⟩ := (seat.tip (Locate.addr c 0) (fun _ => j) rfl rfl).get
  exact Carry.low_eq ⟨a,b,one,two,three⟩

theorem display_tip (seat : Seat c h fb y j) : Display c m h fb 0 y .nil :=
  ⟨rfl,by rw [seat_slot seat];exact seat⟩

variable {tX : Tier n}

theorem Display.link
    (ready : Display c m h fb n tX w)
    (node : i∈Sentinels.Symbolic.nodes n tX) : LinkedHead c h i := by
  induction n generalizing w with
  | zero =>
    rw [Display] at ready
    obtain ⟨_,seat⟩ := ready
    obtain rfl := List.mem_singleton.mp node
    obtain ⟨_,rd,_,link⟩ := seat.page
    exact ⟨seat.live,_,rd,link⟩
  | succ n ih =>
    rw [Display] at ready
    rcases List.mem_cons.mp node with rfl|lower
    · exact ready.1
    obtain ⟨e,hit,mem⟩ := List.mem_flatMap.mp lower
    obtain ⟨_,child_⟩ := ready.2.2 e hit
    exact ih child_ mem

theorem item_labels (c : Config) (n : ℕ) (pg : Sentinels.Symbolic.Page (Tier n)) :
    PageCollectMachine.items (Page.named c.tag (treeNamed c.tag n) pg)=
      pg.items.map (Item.named c.tag (treeNamed c.tag n)) := by
  induction pg <;> simp_all [PageCollectMachine.items,Page.named,Sentinels.Symbolic.Page.items]

theorem child_label {t : Tier (n+1)} {e : Item (Sentinels.Symbolic.RecordKeys.Tree n)}
    (mem : e∈PageCollectMachine.items (tree c (n+1) t).2.dir) :
    ∃a∈t.2.dir.items,tree c n a.data=e.data := by
  change e∈PageCollectMachine.items (Page.named c.tag (treeNamed c.tag n) t.2.dir) at mem
  rw [item_labels] at mem
  obtain ⟨a,hit,rfl⟩ := List.mem_map.mp mem
  exact ⟨a,hit,rfl⟩

theorem Display.rep
    (ready : Display c m h fb n tX w)
    (safe : Closed c m h) :
    VerticalPathMachine.Rep c.page (Arena.project (mask h (hidden c m))) n (tree c n tX) := by
  induction n generalizing w with
  | zero =>
    rw [Display] at ready
    obtain ⟨_,seat⟩ := ready
    obtain ⟨_,hit,nil_,_⟩ := seat.page
    exact ⟨_,LeafPage.data (kept_page (safe.allocated _ seat.live) hit),nil_⟩
  | succ n ih =>
    rw [Display] at ready
    obtain ⟨head,⟨_,_,page⟩,children⟩ := ready
    obtain ⟨v,root,read,ptr,dir⟩ := page.numeric
    refine ⟨_,root,LeafPage.data (kept_page (safe.allocated _ head.1) read),ptr,?_,?_⟩
    · rw [mask_project]
      have same : Locate.addr c n=(fun t => c.page (VerticalPathMachine.nodeId n t)) := by
        cases n <;> rfl
      rw [same] at dir
      exact safe.guarded.query dir
    · intro x
      obtain ⟨e,mem,eq⟩ := List.mem_map.mp (Flat.path (↑x) (tree c (n+1) tX).2.dir)
      obtain ⟨a,hit,link⟩ := child_label (c:=c) (n:=n) (t:=tX) mem
      obtain ⟨_,done⟩ := children _ hit
      rw [←eq,←link]
      exact ih done

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
