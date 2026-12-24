module

public import DCH.Hull.ChartBucketRisePatchStockItems
import Mathlib.Tactic

/-! Project an actual parent edit through the rest of the machine run. This includes the page marker, secondary table and every child reference. -/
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

theorem Backed.saved
    (panel : Backed c m fb h x height parent a f_ pin_ A src_ changed_ remaining above barrier)
    (later : Preserves (mask q (above∪barrier)) k)
    (stored : Reserved c m q f_.page a)
    (ptr_ : marker q a.descriptor=some (.ptr f_.mark)) :
    Reserved c m k f_.page a ∧ ∀i∈envelope a f_.page f_.mark,
      (Arena.project (F:=4) (mask k (images c m))).lookup i=(Arena.project q).lookup i := by
  have shape (i) (live : i∈q.keys) (off : i∉above∪barrier) : k.lookup i=q.lookup i := by
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp live
    exact (later _ _ ((lookup_mask _ off).trans rd)).trans rd.symm
  have clear (i) (hit : i∈envelope a f_.page f_.mark) := Finset.disjoint_left.mp panel.clear hit
  have eq (i) (hit : i∈envelope a f_.page f_.mark) : k.lookup i=q.lookup i :=
    shape i (envelope_live stored.physical ptr_ hit) (fun bad => clear i hit
      (Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_right bad))
  have local_ (i) (hit : i∈a.mask f_.page) := eq i (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hit))
  refine ⟨⟨stored.physical.transport local_ ?_ ?_,stored.private_,?_⟩,?_⟩
  · intro i hi
    have mem := stored.physical.contents.base.state.live hi
    exact shape i (Payload.kept (localKept q (cells a.children)) (Payload.kept (localKept _ a.ordinary) mem))
      (panel.images_ _ hi)
  · intro i at_ v rd
    obtain rfl := Word.ptr.inj (Option.some.inj (at_.symm.trans ptr_))
    rw [Arena.project_lookup,eq _ (Finset.mem_insert_self ..),←Arena.project_lookup]
    exact rd
  · intro i at_
    apply stored.tip i
    simpa only [Shield.marker,local_ a.descriptor (by simp [Layout.mask])] using at_
  · intro i hi
    have free : i∉images c m := fun bad => clear _ hi (Finset.mem_union_right _ (Finset.mem_union_left _ bad))
    rw [Arena.project_lookup,lookup_mask _ free,eq _ hi,←Arena.project_lookup]

def MountedRoom (h : Rows 6) (fb : Row) (tag : Point→ℕ) (p hd : ℕ)
    (st : Sentinels.Symbolic.RecordKeys.Store ℕ) :=
  ∃f pin A,f.page=p ∧ f.header=hd ∧ f.arity=st.arity ∧ Patch.Mounted (Arena.project h) f pin ∧
    Foot id (Pin id (Carry.slot (Arena.project h)) fb tag (Arena.project h)) (Arena.project h) st.dir pin A

structure Racked (c : Config) (m : Fleet) (h : Rows 6) (fb : Row)
    (height : ℕ) (parent : Tier (height+2)) (a : Layout) : Prop where
  reserved : Reserved c m h (c.page parent.1) a
  room : Room (mask h (images c m)) fb c.tag (c.page parent.1) a (namedStore c c.page (height+1) parent)
  children : outsideRows c m fb h a (c.page parent.1) (namedStore c c.page (height+1) parent)
  root_ : let base := Arena.project (F:=4) (mask h (images c m))
    Bounds id (Carry.slot base) fb c.tag base (key c c.page (height+2) parent)
  mounted : MountedRoom (mask h (images c m)) fb c.tag (c.page parent.1) a.header
    (namedStore c c.page (height+1) parent)

theorem Racked.ready (done : Racked c m k fb height parent a) :
    Room k fb c.tag (c.page parent.1) a (namedStore c c.page (height+1) parent) :=
  done.room.mono (NavigationSpliceRepack.projected (mask_keep _ _))

theorem Backed.racked
    (panel : Backed c m fb h x height parent a f_ pin_ A src_ changed_ remaining above barrier)
    (start_ : Forward c fb h c.page x first parent.1 height (Carry.child c x (height+1) parent) child_
      changed_ (remaining∪excluded c m barrier) trash (Carry.frame c x (height+1) parent::stack) u)
    (done : PublishedOne c c m fb u v trash stack c.page x height parent a f_ pin_ A
      (Carry.slot (region (clean u.heap trash) (remaining∪excluded c m barrier)))
      (region (clean u.heap trash) (remaining∪excluded c m barrier)) (key c c.page (height+1) child_))
    (later : Preserves (mask (clean v.heap trash) (above∪barrier)) k) :
    Racked c m k fb height (updatedParent c x height parent child_) a := by
  obtain ⟨new_,active,_,held⟩ := done.output
  obtain ⟨res,rows⟩ := panel.saved later done.reserved held.mark
  have base_ := panel.kept done.effect later
  have through : Preserves (masked a f_.page k (images c m)) (mask k (images c m)) :=
    NavigationSpliceRepack.hide (a.subset _ _) _
  have live := active.move (k:=Arena.project (mask k (images c m)))
    (fun i hi => rows i (held.covers panel.member hi))
    (fun _ _ rd => NavigationSpliceRepack.projected through _ _ (base_ _ _ rd))
  have reg := panel.current.resident
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [reg] at res;exact res
  · exact ⟨f_,new_,A,reg,panel.current.arity,
      ⟨held.desc,held.header,live.page.toFace,held.group,held.low,held.high⟩,panel.member,live.apart,
      live.local_.move (fun _ _ => rfl) (fun _ _ _ _ pin => pin_lift pin live.kept)⟩
  · have ok := panel.rows start_ base_
    rw [reg] at ok
    exact ok
  · have summary := Carry.to_slot (live.bounds (slots:=fun _ => f_.low) rfl)
    rw [namedStore,Carry.datum_eq,reg] at summary
    exact summary
  · exact ⟨f_,new_,A,reg,held.header.symm,panel.current.arity,live.page,
      live.local_.move (fun _ _ => rfl) (fun _ _ _ _ pin => pin_lift pin live.kept)⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
