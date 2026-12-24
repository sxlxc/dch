module

public import DCH.Hull.ChartBucketRisePatchFitReopen
import Mathlib.Tactic

/-! A protected child remains editable when its physical rows are reattached to the returned heap. -/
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

open NavigationSpliceRepack (hide)
theorem reserve_more
    (stored : Reserved c m h p a) (keep : Preserves h k) :
    Reserved c m k p a := by
  obtain ⟨_,rd,_⟩ := stored.physical.head
  refine ⟨stored.physical.save keep,stored.private_,?_⟩
  intro j hit
  apply stored.tip j
  rw [Shield.marker,keep _ _ rd] at hit
  rw [Shield.marker,rd]
  exact hit

theorem edge_more {u : Cell} (edge : Edge c m h fb p a u elem)
    (keep : Preserves h k) : Edge c m k fb p a u elem := by
  have sub : Preserves (a.kept p h) (a.kept p k) := by
    rw [kept_eq,kept_eq];exact hide keep _
  have pass : Preserves (masked a p h (images c m)) (masked a p k (images c m)) := hide sub _
  exact ⟨edge.1.mono (NavigationSpliceRepack.projected keep),
    edge.2.1.mono (NavigationSpliceRepack.projected pass),edge.2.2⟩

theorem Data.more
    (data : Data c m h source fb first height parent a)
    (keep : Preserves h k) : Data c m k source fb first height parent a := by
  have sub : Preserves (a.kept (c.page parent.1) h) (a.kept (c.page parent.1) k) := by
    rw [kept_eq,kept_eq];exact hide keep _
  exact ⟨data.active,reserve_more data.stored keep,data.ordinary,data.history,data.length,data.distinct,
    fun _ _ rd => sub _ _ (data.source_ _ _ rd),data.young,data.canonical,fun _ agree =>
      (data.children _ agree).imp (fun _ _ edge => edge_more edge keep)⟩

theorem relabel_rows
    (step : Growth c post n)
    (entries_ : List.Forall₂ (Located c h fb keys) cs es)
    (keep : Preserves h k) :
    List.Forall₂ (Located post k fb keys) cs es := by
  induction entries_ with
  | nil => exact .nil
  | cons row _ ih =>
    obtain ⟨y,rfl,seat,desc⟩ := row
    refine .cons ⟨y,?_,step.seat seat keep,?_⟩ ih
    · simp only [PairPage.item,PairPage.name,step.tag]
    · rw [step.address _ seat.live]
      exact desc.mono (NavigationSpliceRepack.projected keep)

theorem Expanded.writable
    (ext : Expanded c post m b own k n db)
    (was : Writable c m h source fb z a)
    (prior_ : Preserves h own) (keep : Preserves h k) :
    Writable post b k source fb z a := by
  have held := ext.reserved (reserve_more was.reserved prior_) (reserve_more was.reserved keep) was.active
  have physical := held.physical
  have growth_ := ext.growth_
  have sub : Preserves (a.kept (c.page z.1) h) (a.kept (post.page z.1) k) := by
    rw [growth_.address _ was.active,kept_eq,kept_eq]
    exact hide keep _
  have pass : Preserves (masked a (c.page z.1) h (images c m))
      (masked a (post.page z.1) k (images post b)) := by
    have pass' : Preserves (masked a (c.page z.1) h (images c m))
        (masked a (post.page z.1) k (images c m)) := hide sub _
    exact fun _ _ rd => mask_subset ext.image _ _ _ (pass' _ _ rd)
  have tab := was.table
  have same : store post z=store c z := by simp only [store,tree,growth_.tag]
  refine ⟨(growth_.active _).mpr (Or.inr was.active),held,⟨⟨_,_,physical.contents⟩,
    physical.spine,physical.head,tab.distinct,tab.measured,tab.ordinary,?_,physical.live,
    fun _ _ rd => sub _ _ (tab.keys _ _ rd),?_,?_⟩,?_⟩
  · rw [same];exact tab.history
  · rw [same];exact tab.canonical
  · rw [same];exact relabel_rows growth_ tab.alignment sub
  · unfold Aligned
    rw [same];exact relabel_rows growth_ was.align pass

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
