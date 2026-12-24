module

public import DCH.Hull.ChartBucketRisePatchDisplay
import Mathlib.Tactic

/-! An arbitrary-height physical chart supplies the ordinary query path, update sidecars and stable back-pointers in the same heap. -/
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

theorem Display.stored
    (ready : Display c m h fb n tX w) (safe : Closed c m h) :
    HierarchySeekMachine.Stored (Locate.addr c) (physicalSlots c h) fb c.tag
      (Arena.project (mask h (hidden c m))) n (tree c n tX) w := by
  induction n generalizing w with
  | zero =>
    rw [Display] at ready
    obtain ⟨rfl,seat⟩ := ready
    have bound := seat.tip (Locate.addr c 0) (physicalSlots c h 0) rfl rfl
    obtain ⟨_,_,_,_,_,_,_,key,_,valid,_⟩ := bound.get
    change PageKeyMachine.CutAt (Arena.project h) fb (physicalSlots c h 0 (tree c 0 tX))
      (.key (tree c 0 tX).2) at key
    rw [mask_project]
    exact .leaf (safe.guarded.shield.hold key seat.use.closed) (safe.guarded.shield.cut key) valid
  | succ n ih =>
    rw [Display] at ready
    obtain ⟨_,⟨side,rfl,page⟩,children⟩ := ready
    let _ : Nonempty Word := ⟨.nil⟩
    let P := fun (e : Item (Sentinels.Symbolic.RecordKeys.Tree n)) (w : Word) =>
      HierarchySeekMachine.Stored (Locate.addr c) (physicalSlots c h) fb c.tag
        (Arena.project (mask h (hidden c m))) n e.data w
    obtain ⟨hi,at_⟩ := page.historical
    have view_ : NavigationSidecar.At (Locate.addr c n) (physicalSlots c h n) fb c.tag
        (Arena.project (mask h (hidden c m))) (tree c (n+1) tX).2 side
        (physicalSlots c h (n+1) (tree c (n+1) tX)) hi := by
      rw [mask_project]
      exact safe.guarded.sidecar at_
    refine NavigationSidecar.At.hierarchy (addr:=Locate.addr c) (slots:=physicalSlots c h)
      (t:=tree c (n+1) tX) view_ rfl (next:=fun e => Classical.epsilon (P e)) ?_
    intro e mem
    obtain ⟨a,hit,link⟩ := child_label (c:=c) (n:=n) (t:=tX) mem
    obtain ⟨w,done⟩ := children _ hit
    apply Classical.epsilon_spec (p:=P e)
    exact ⟨w,show HierarchySeekMachine.Stored _ _ _ _ _ _ e.data w from link ▸ ih done⟩

theorem Display.directories
    (ready : Display c m h fb n tX w) (safe : Closed c m h)
    (ptr : c.root=.ptr (c.page (Sentinels.Symbolic.self n tX).addr))
    (eq : epoch.tree.root=.live n tX) :
    Routing c h m epoch ∧ Stream.Stable c h m epoch fb w := by
  let q := mask h (hidden c m)
  have clear : ∀i∈q.keys,i∈c.pages ∨ i∉c.area m := by
    rw [show q.keys=h.keys\hidden c m from mask_keys ..]
    intro i hi
    have free := (Finset.mem_sdiff.mp hi).2
    simp only [PairPage.hidden,Finset.mem_sdiff] at free
    tauto
  refine ⟨⟨⟨Arena.project q,?_,NavigationSpliceRepack.projected (mask_keep _ _),?_⟩,?_⟩,
    ⟨q,⟨?_,?_⟩,mask_keep _ _,clear⟩⟩
  · rw [eq,Root.named]
    refine ⟨?_,ready.rep safe⟩
    cases n <;> exact ptr
  · rw [Arena.project_keys];exact clear
  · rw [eq]
    exact fun i hi => (ready.link hi).1
  · rw [eq,Root.named]
    exact ⟨_,ready.stored safe⟩
  · rw [eq]
    intro i hi
    obtain ⟨active,_,read,back⟩ := ready.link hi
    exact ⟨_,kept_page (safe.allocated _ active) read,back⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
