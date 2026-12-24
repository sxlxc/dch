module

public import DCH.Hull.ChartBucketRisePatchBeneath
import Mathlib.Tactic

/-! A statically checked stack of parent pages. The same layout is retained through every in-place edit. -/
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

theorem Backed.panel
    (old : Backed c m fb h x height parent a f_ pin_ A src_ changed_ remaining above barrier) :
    Panel c c m fb h c.page x height parent a f_ pin_ A src_ changed_ remaining above := by
  have current := old.current
  refine ⟨current.canonical,current.page_,current.resident,current.arity,current.houses,current.reserved,
    current.lay,current.clear,old.prior,(current.houses.covers old.member).trans old.covers,
    current.apart.mono_right Finset.subset_union_left,current.unchanged,current.protect,current.secondary,?_⟩
  intro e mem t_ arg entry_
  apply pin_lift (current.others e mem t_ arg entry_)
  rw [sheltered,sheltered,region,region,mask_union,mask_union]
  exact Patch.loosen _ (Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _))

theorem Room.backed
    (data : Data c m h source fb first height parent a)
    (old : Room h fb c.tag (c.page parent.1) a (namedStore c c.page (height+1) parent))
    (mark : marker h a.descriptor=some (.ptr marker_))
    (away : Disjoint (envelope a (c.page parent.1) marker_) slice)
    (after : Disjoint (envelope a (c.page parent.1) marker_) above)
    (secondary : ∀i∈(m (c.page parent.1)).image.rows,i∉slice)
    (below : changed_⊆slice)
    (other : lowerSafe c fb h x height parent (envelope a (c.page parent.1) marker_∪above∪slice))
    (joint : Joint c.registry c.extra c.pages c.page c.point h db.links m)
    (empty : Disjoint h.keys barrier)
    (clean_ : Disjoint above (images c m)) :
    let remaining := envelope a (c.page parent.1) marker_∪above
    ∃f p A src_,Backed c m fb h x height parent a f p A src_ changed_ remaining above barrier ∧
      raised changed_ A f⊆slice∪(a.mask (c.page parent.1)).toFinset := by
  have member := joint.allocated _ data.active
  have safe := envelope_excludes data.stored mark joint member empty
  have clear := Finset.disjoint_union_right.mpr ⟨after,safe⟩
  have used := lower_protected data other empty
  rw [Finset.union_right_comm,Finset.union_assoc (envelope _ _ _) above] at used
  obtain ⟨f,p,A,src_,panel,size⟩ := old.panel data mark away clear secondary below used
  rw [←Finset.union_assoc (envelope _ _ _) above] at panel
  have same := Word.ptr.inj (Option.some.inj (panel.houses.mark.symm.trans mark))
  refine ⟨f,p,A,src_,⟨panel,old.hasSide panel.houses,Finset.subset_union_right,
    by rw [same,panel.page_];exact Finset.subset_union_left,
    by rw [same,panel.page_];exact clear,?_,?_⟩,size⟩
  · intro e hit
    apply Carry.to_slot
    apply (used e hit).mono
    rw [sheltered,region,region,mask_union,←Finset.union_assoc (envelope _ _ _) above]
    exact Patch.loosen _ (Finset.union_subset_union (Finset.Subset.refl _) below)
  rw [panel.page_]
  intro i hi
  have mem : i∈images c m := Finset.mem_biUnion.mpr ⟨_,member,hi⟩
  exact fun bad => (Finset.mem_union.mp bad).elim (fun hit => Finset.disjoint_left.mp clean_ hit mem)
    (Finset.disjoint_left.mp empty (joint.live (images_inside _ _ mem)))

inductive Stock (c : Config) (m : Fleet) (fb : Row) (h : Rows 6) (layout_ : ℕ→Layout) (x : Leaf)
    (first : ℕ) (barrier : Finset ℕ) :
    (n : ℕ) → Tier (n+1) → ℕ → Finset ℕ → Finset ℕ → List Record →
      (height : ℕ) → Tier (height+1) → Finset ℕ → Prop
  | root {n : ℕ} {z : Tier (n+1)} {W} :
      Stock c m fb h layout_ x first barrier n z first W ∅ [] n z W
  | up {n : ℕ} {parent : Tier (n+2)} {j : ℕ} {W R N : Finset ℕ} {fs : List Record}
      {height : ℕ} {t : Tier (height+1)} {final_ : Finset ℕ} {f p A src_}
      (panel : Backed c m fb h x n parent (layout_ parent.1) f p A src_ W R N barrier)
      (rest : Stock c m fb h layout_ x first barrier (n+1) parent j (raised W A f) N fs height t final_) :
      Stock c m fb h layout_ x first barrier n (Carry.child c x (n+1) parent) parent.1 W R
        (Carry.frame c x (n+1) parent::fs) height t final_

theorem Stock.levels
    (old : Stock c m fb h layout_ x first barrier n₀ origin j changed_ remaining stack height finalTree final_) :
    Levels c c m fb h c.page x first n₀ origin j changed_ remaining stack height finalTree final_ := by
  induction old with
  | root => exact .root
  | up panel _ ih => exact .up panel.panel ih

theorem Stock.promote
    (old : Stock c m fb h layout_ x first barrier n₀ origin j changed_ remaining stack height finalTree final_)
    (keep : Preserves (mask h changed_) k) :
    Stock c m fb k layout_ x first barrier n₀ origin j changed_ remaining stack height finalTree final_ := by
  induction old with
  | root => exact .root
  | up panel _ ih =>
    refine .up (panel.promote keep) (ih ?_)
    intro i row rd
    apply keep
    rw [mask_lookup] at rd
    split at rd
    · contradiction
    rename_i off
    exact (lookup_mask _ (fun hit => off (Finset.mem_union_left _ hit))).trans rd

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
