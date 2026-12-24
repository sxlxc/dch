module

public import DCH.Hull.ChartBucketRisePatchFitShared
import Mathlib.Tactic

/-! Read the parent-to-child edge through the protected child's descriptor. Ordinary and historical handles agree on both heaps. -/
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

variable {marks : ℕ→ℕ} {st : Sentinels.Symbolic.RecordKeys.Store ℕ} {tag : Point→ℕ}
open NavigationSpliceRepack (hide)
open PageResidentMachine (item)

theorem edges_under {entries_ : List Element}
    (old : List.Forall₂ (Label c h) cs entries_) (sub : Preserves k h)
    (visible : ∀e∈entries_,let base := Arena.project (F:=4) (masked a p k (images c m))
      Bounds id (Carry.slot base) fb c.tag base e) :
    List.Forall₂ (Edge c m k fb p a) cs entries_ := by
  induction old with
  | nil => exact .nil
  | @cons u e _ _ label _ ih =>
    have valid := visible e List.mem_cons_self
    obtain ⟨row,d,read,field,ref⟩ := valid.indexed e List.mem_cons_self
    have through : Preserves (masked a p k (images c m)) k :=
      fun _ _ hit => a.subset p k _ _ (mask_keep _ _ _ _ hit)
    have at_ : Held (Arena.project k) e.data 3 (.ptr d) :=
      ⟨row,NavigationSpliceRepack.projected through _ _ read,field⟩
    obtain rfl := Word.ptr.inj (Carry.field_unique (at_.mono (NavigationSpliceRepack.projected sub)) label.1)
    exact .cons ⟨at_,⟨ref,valid⟩,label.2⟩ (ih (fun e hit => visible e (List.mem_cons_of_mem _ hit)))

theorem Data.under
    (old : Data c m h source fb first height parent a)
    (sub : Preserves k h)
    (stored : Reserved c m k (c.page parent.1) a)
    (payload : Preserves source k)
    (visible : outsideRows c m fb k a (c.page parent.1) (namedStore c c.page (height+1) parent)) :
    Data c m k source fb first height parent a := by
  refine ⟨old.active,stored,old.ordinary,old.history,old.length,old.distinct,?_,old.young,old.canonical,?_⟩
  · intro i row rd
    exact (a.outside (c.page parent.1) k (off (Finmap.mem_of_lookup_eq_some (old.source_ _ _ rd)))).trans
      (payload _ _ rd)
  · intro page agree
    simp only [namedStore,Sentinels.Symbolic.RecordKeys.Store.named,agree_layer old.young agree]
    exact edges_under ((old.children c.page (fun _ _ => rfl)).imp (fun _ _ edge => edge.lab)) sub visible

theorem Zoning.reserve
    (design : Zoning c m h source ids layout_ marks)
    (apart : OffBranch c ids layout_ marks A height nodeX)
    (mem : nodeX.1∈ids) (pages : c.page nodeX.1∈c.pages)
    (old : Reserved c m h (c.page nodeX.1) (layout_ nodeX.1)) :
    Reserved c m (mask h A) (c.page nodeX.1) (layout_ nodeX.1) := by
  have dis := Finset.disjoint_right.mp (apart.entry mem)
  have area : ∀i∈(layout_ nodeX.1).mask (c.page nodeX.1),i∉A :=
    fun _ hi => dis (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hi))
  have image_ : ∀i∈(m (c.page nodeX.1)).image.rows,i∉A := fun _ hi =>
    Finset.disjoint_right.mp (design.secondary.mono_left apart.covered) (Finset.mem_biUnion.mpr ⟨_,pages,hi⟩)
  have tip : ∀i,marker h (layout_ nodeX.1).descriptor=some (.ptr i) → i∉A := by
    intro i hi
    obtain rfl := Word.ptr.inj (Option.some.inj (hi.symm.trans (design.mark _ mem)))
    exact dis (Finset.mem_insert_self ..)
  refine ⟨old.physical.restrict area image_ tip,old.private_,?_⟩
  intro i hi
  rw [Shield.marker,lookup_mask _ (area _ (by simp [Layout.mask]))] at hi
  exact old.tip _ hi

theorem identify_child {ok : Tier n→Prop} {pg : Sentinels.Symbolic.Page (Tier n)}
    (well : Well n ok pg)
    (hit : elem∈PageCollectMachine.items (Page.named c.tag (location c.page n) pg)) :
    ∃e∈pg.items,elem=key c c.page n e.data := by
  induction well with
  | @tip t _ =>
    obtain rfl := List.mem_singleton.mp hit
    exact ⟨_,List.mem_cons_self,by cases n <;> rfl⟩
  | link _ _ il ir =>
    rw [Sentinels.Symbolic.Page.link,Page.named,PageCollectMachine.items] at hit
    rcases List.mem_append.mp hit with left|right
    · obtain ⟨e,mem,eq⟩ := il left
      exact ⟨e,List.mem_append_left _ mem,eq⟩
    · obtain ⟨e,mem,eq⟩ := ir right
      exact ⟨e,List.mem_append_right _ mem,eq⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
