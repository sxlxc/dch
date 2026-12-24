module

public import DCH.Hull.ChartBucketRisePatchCascadeVisible
import Mathlib.Tactic

/-! Both arity branches publish usable child links in the visible rows and preserve every other live region. -/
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


variable {st : Entries} {site_ : Carry.Focus} {low high : Element} {ls rs : List Cell}
  {cell : Cell} {depth : ℕ}
variable {lo hi : ℕ} {sl sr : Entries} {other desc hdr : ℕ}

theorem published_tip {w image depth tk}
    (pub : NavigationPublishSplit.Published id tk fb c.tag h p d hd image depth ord nav st w)
    (visible : Shield.Visible id tk fb c.tag h p hd st A)
    (numeric : Shield.Numeric h d A) (safe : p∉A ∧ d∉A ∧ hd∉A)
    (free : ∀i,marker h d=some (.ptr i) → i∉A) :
    Tip fb c.tag (region h A) d (PageResidentMachine.item p st.dir) := by
  obtain ⟨_,_,_,_,_,bound⟩ := Rise.operand pub visible numeric safe free id p rfl
  rw [mask_project] at bound
  exact tip_of_bound (from_split pub) (region_kept h A) bound

theorem PackedParent.published
    (made : PackedParent c fb u v p a slot A st site_ low high d de ls cell rs j ord nav side lo hi root) :
    NavigationPublishSplit.Published id (tokens a p u.heap A) fb c.tag v.heap p a.descriptor
      a.header slot.image slot.history ord nav (packed st site_ low high)
        (NavigationChildren.start (newCells ls cell rs d de j)) := by
  let cells_ := newCells ls cell rs d de j
  refine ⟨NavigationSpliceRepack.lift (show NavigationRepack.Resident (externalHeap v.heap cells_)
    p a.descriptor a.header slot.image slot.history ord nav from made.physical.contents)
    (localKept _ _),made.physical.head,_,_,_,_,made.source,made.sidecar,made.bound,made.link⟩

theorem PackedParent.tip
    (ok : Prepared c fb u p a slot A marker_ st site_ low high d de ls cell rs)
    (live : A⊆u.heap.keys) {time peak} (run : Up.fit.Runs u v time peak)
    (made : PackedParent c fb u v p a slot A st site_ low high d de ls cell rs j ord nav side lo hi root) :
    Tip fb c.tag (region v.heap A) a.descriptor (PageResidentMachine.item p (packed st site_ low high).dir) := by
  obtain ⟨visible,numeric,mark⟩ := pack_visible ok live run
  have safe : ∀i∈envelope a p marker_,i∉A := Finset.disjoint_left.mp ok.free
  refine published_tip made.published visible numeric
    ⟨safe p (by simp [envelope,Layout.mask]),safe _ (by simp [envelope,Layout.mask]),
      safe _ (by simp [envelope,Layout.mask])⟩ ?_
  intro i hit
  rw [mark,ok.marked] at hit
  obtain rfl := Word.ptr.inj (Option.some.inj hit)
  exact safe _ (Finset.mem_insert_self ..)

theorem DividedParent.tips
    (ok : Prepared c fb u p a slot A marker_ st site_ low high d de ls cell rs)
    (live : A⊆u.heap.keys)
    (made : DividedParent c fb u v p a slot A st site_ low high d de ls cell rs sl sr j other desc hdr ord nav ord' nav') :
    Tip fb c.tag (region v.heap A) a.descriptor (PageResidentMachine.item p sl.dir) ∧
      Tip fb c.tag (region v.heap A) desc (PageResidentMachine.item other sr.dir) := by
  have inside := live_mask ok.free live
  have separate := inside.trans (Payload.kept made.twins.keep)
  rw [spare_keys,spare_keys] at separate
  have away {i} (h : i∈A) := (Finset.mem_sdiff.mp (separate h)).2
  have excluded_ {i} (h : i∈A) := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (separate h)).1).2
  have twins := made.twins
  refine ⟨published_tip twins.left twins.lview twins.lkey
      ⟨fun h => away h (by simp),fun h => away h (by simp),fun h => away h (by simp)⟩ ?_,
    published_tip twins.right twins.rview twins.rkey
      ⟨fun h => excluded_ h (by simp),fun h => excluded_ h (by simp),fun h => excluded_ h (by simp)⟩
      (fun i hit mem => (twins.fresh i hit).1 (inside mem))⟩
  intro i hit
  rw [made.mark,ok.marked] at hit
  obtain rfl := Word.ptr.inj (Option.some.inj hit)
  exact Finset.disjoint_left.mp ok.free (Finset.mem_insert_self ..)

theorem DividedParent.kept
    (made : DividedParent c fb u v p a slot A st site_ low high d de ls cell rs sl sr j other desc hdr ord nav ord' nav') :
    Preserves (a.kept p u.heap) v.heap :=
  fun i row rd => spare_kept _ _ _ _ _ _ i row (spare_kept _ _ _ _ _ _ i row (made.twins.keep i row rd))

theorem PackedParent.kept
    (made : PackedParent c fb u v p a slot A st site_ low high d de ls cell rs j ord nav side lo hi root) :
    Preserves (a.kept p u.heap) v.heap :=
  fun i row rd => Layout.subset _ _ _ i row (made.keep i row rd)

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
