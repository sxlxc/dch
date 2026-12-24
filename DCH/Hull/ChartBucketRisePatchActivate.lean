module

public import DCH.Hull.ChartBucketRisePatchScratch
import Mathlib.Tactic

/-! Complete the singleton return from the suspended search representation. Scratch pointers and the caller’s ownership chain are derived from the stack and threaded to the next ancestor. -/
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


structure Attached (c P : Config) (m : Fleet) (fb : Row) (h : Rows 6) (trash : List ℕ)
    (page : ℕ→ℕ) (x : Leaf) (height : ℕ) (parent : Tier (height+2))
    (a : Layout) (f : Shell) (pin_ : Ports) (A : Finset ℕ)
    (src_ : Item ℕ → Ports → ℕ → Prop) (slots : ℕ→ℕ) (base : Rows 4) (elem : Item ℕ) : Prop where
  canonical : NavigationTraversal.Canonical (namedStore c page (height+1) parent).dir
  page_ : f.page=c.page parent.1
  arity : f.arity=parent.2.arity
  houses : Houses (clean h trash) a f pin_ A
  reserved : Reserved P m (clean h trash) f.page a
  lay : Foot id src_ (view h trash) (namedStore c page (height+1) parent).dir pin_ A
  same : (namedFocus c page x (height+1) parent).entry.data=elem.data
  source : Kept base (view h trash)
  outside_ : Disjoint base.keys (f.region∪A)
  clear : Disjoint f.region A
  others : Others c page x height parent src_ slots fb base
  fresh : NavigationBuildMachine.Bounds id slots fb c.tag base elem

structure PublishedOne (c P : Config) (m : Fleet) (fb : Row) (u v : Split.Log.Mem) (trash : List ℕ)
    (stack : List Record) (page : ℕ→ℕ) (x : Leaf) (height : ℕ) (parent : Tier (height+2))
    (a : Layout) (f : Shell) (pin_ : Ports) (A : Finset ℕ)
    (slots : ℕ→ℕ) (base : Rows 4) (elem : Item ℕ) : Prop where
  result : ∃dir new_,(answer c page x height parent elem).ret=.one ⟨f.arity,dir⟩ ∧
      Patch.Active id slots fb c.tag base (view v.heap trash) dir new_ f A ∧ new_.node=pin_.node ∧
      Houses (clean v.heap trash) a f new_ A
  reserved : Reserved P m (clean v.heap trash) f.page a
  effect : Mutation (clean u.heap trash) (clean v.heap trash) (A∪f.mutable)
  swept : Suspended c v trash stack
  carry : ∃tail,Carried u v f tail
  size : v.size=u.size

theorem attached_runs (s : Split.Log.Mem)
    (input : Attached c P m fb s.heap trash page x height parent a f_ pin_ A src_ slots base elem)
    (pending : Suspended c s trash (Carry.frame c x (height+1) parent::stack))
    (pg : s.reg 45=.ptr elem.data) :
    ∃t,hop.Runs s t (costOne c page x height parent elem) s.size ∧
      PublishedOne c P m fb s t trash stack page x height parent a f_ pin_ A slots base elem := by
  obtain ⟨j,cursor,tail,R₀,ptr_,rd,raw,scratch,pop⟩ := pending.pop
  have frame_ : (Arena.project (F:=4) s.heap).lookup j=some (frameRow f_.page parent.2.arity cursor tail) := by
    rw [input.page_]
    exact rd
  have face_ : Patch.Face (view s.heap trash) f_ pin_ := input.houses.face
  have live := Finset.union_subset face_.live input.lay.live
  have clear : Disjoint f_.region (R₀∪A) :=
    Finset.disjoint_union_right.mpr ⟨(scratch_off scratch face_.live).symm,input.clear⟩
  obtain ⟨one,two⟩ := Finset.disjoint_union_right.mp input.outside_
  have base_ : Kept base (Arena.project s.heap) :=
    fun i r rd => view_kept _ _ _ _ (input.source i r rd)
  have off : Disjoint base.keys (R₀∪A) := Finset.disjoint_union_right.mpr
    ⟨(scratch_off scratch (PageSeekMachine.kept_keys input.source)).symm,two⟩
  obtain ⟨t,dir,new_,run,eq,change_,active,root,carry_⟩ :=
    hop_runs s input.canonical input.arity input.lay (fun _ hi => view_same (input.lay.live hi))
      input.same base_ off input.others input.fresh raw (scratch_off scratch input.lay.live)
      (face_.move (fun _ hi => view_same (face_.live hi))) clear one pg ptr_ frame_
  have effect := changed_clean change_ scratch
  have fresh_ := fresh_active active input.source change_ live
  have saved := input.houses.renew input.reserved fresh_.page effect
  have house : Houses (clean t.heap trash) a f_ new_ A :=
    ⟨input.houses.desc,input.houses.header,fresh_.page.toFace,input.houses.group,input.houses.low,input.houses.high⟩
  exact ⟨t,run,⟨dir,new_,eq,fresh_,root,house⟩,saved,effect,pop carry_ change_ live,
    ⟨tail,carry_⟩,congrArg Finset.card change_.shape⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
