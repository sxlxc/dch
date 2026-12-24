module

public import DCH.Hull.ChartBucketRisePatchSplice
import Mathlib.Tactic

/-! Lift the static stack certificate from the original resident heap across a repack of its selected child. Only readers outside the writable footprint need remain live. -/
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

theorem sheltered_lift (keep : Preserves (mask h changed_) k) (R : Finset ℕ) :
    Kept (sheltered h changed_ R) (sheltered k changed_ R) := by
  have projected_ := NavigationSpliceRepack.projected keep
  rw [mask_project] at projected_
  intro i v rd
  simp only [sheltered,region,mask_lookup] at rd ⊢
  split at rd
  · contradiction
  rename_i off
  split at rd
  · contradiction
  rename_i out_
  have live := projected_ i v ((lookup_mask _ off).trans rd)
  rw [ite_eq_right off,ite_eq_right out_];exact live

theorem Panel.promote (panel : Panel c P m fb h page x height parent a f_ pin_ A src_ changed_ remaining above)
    (keep : Preserves (mask h changed_) k) :
    Panel c P m fb k page x height parent a f_ pin_ A src_ changed_ remaining above := by
  have same (i) (hit : i∈h.keys) (off : i∉changed_) : k.lookup i=h.lookup i := by
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hit
    exact (keep _ _ ((lookup_mask _ off).trans rd)).trans rd.symm
  have live : f_.region∪A ⊆ h.keys := by
    rw [←Arena.project_keys (F:=4)]
    exact Finset.union_subset panel.houses.face.live panel.lay.live
  have rows (i) (hi : i∈f_.region∪A) : (Arena.project (F:=4) k).lookup i=(Arena.project h).lookup i := by
    rw [Arena.project_lookup,Arena.project_lookup,same _ (live hi) (Finset.disjoint_left.mp panel.unchanged hi)]
  have local_ (i) (hi : i∈a.mask f_.page) := same i (panel.reserved.physical.live i hi) (panel.protect _ hi)
  have base := panel.houses
  have face := base.face.move (k:=Arena.project k) (fun i hi => rows i (Finset.mem_union_left _ hi))
  refine ⟨panel.canonical,panel.page_,panel.resident,panel.arity,
    ⟨base.desc,base.header,face,base.group,base.low,base.high⟩,⟨?_,panel.reserved.private_,?_⟩,
    panel.lay.move (fun i hi => rows i (Finset.mem_union_right _ hi)) (fun _ _ _ _ hi => hi),
    panel.clear,panel.future,panel.room,panel.apart,panel.unchanged,panel.protect,panel.secondary,?_⟩
  · apply panel.reserved.physical.transport local_ ?_ ?_
    · intro i hi
      have mem := panel.reserved.physical.contents.base.state.live hi
      apply same i _ (panel.secondary _ hi)
      exact Payload.kept (localKept h (cells a.children)) (Payload.kept (localKept _ a.ordinary) mem)
    · intro i tag v rd
      have eq := Word.ptr.inj (Option.some.inj (tag.symm.trans base.mark))
      subst i
      exact (rows _ (by simp [Patch.Shell.region,Patch.Shell.anchors])).trans rd
  · intro i hit
    apply panel.reserved.tip i
    simpa only [Shield.marker,local_ a.descriptor (by simp [Layout.mask])] using hit
  · intro z hz v arg mem
    exact pin_lift (panel.others z hz v arg mem) (sheltered_lift keep remaining)

theorem Levels.promote
    (levels : Levels c P m fb h page x first n₀ origin j changed_ remaining stack height finalTree final_)
    (keep : Preserves (mask h changed_) k) :
    Levels c P m fb k page x first n₀ origin j changed_ remaining stack height finalTree final_ := by
  induction levels with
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
