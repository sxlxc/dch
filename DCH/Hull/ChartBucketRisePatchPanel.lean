module

public import DCH.Hull.ChartBucketRisePatchSymbol
import Mathlib.Tactic

/-! Rehydrate an unvisited ancestor after lower writes. The off-path children are pinned in the complement of those writes, and the changed child supplies its new terminal interface on that same execution. -/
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


def region (h : Rows 6) (remaining : Finset ℕ) :=
  mask (Arena.project (F:=4) h) remaining

def sheltered (h : Rows 6) (changed_ remaining : Finset ℕ) :=
  mask (region h remaining) changed_

theorem pin_lift {elem : Item ℕ} {q k : Rows 4}
    (old : Pin id slots fb c.tag q elem pin_ i) (keep : Kept q k) :
    Pin id (Carry.slot k) fb c.tag k elem pin_ i := by
  have actual := old.supply.mono keep
  obtain ⟨a,b,d,page_,side_,low,high,lo,hi⟩ := old.pair
  have slot_ : Carry.slot k elem.data=i := Carry.low_eq ⟨a,b,page_.mono keep,side_.mono keep,low.mono keep⟩
  exact ⟨⟨slot_,actual.desc,actual.lower,actual.upper,actual.dir,actual.low,actual.high,actual.cut,actual.valid⟩,
    old.ptr.mono keep,a,b,d,page_.mono keep,side_.mono keep,low.mono keep,high.mono keep,lo.mono keep,hi.mono keep⟩

theorem sheltered_pass (step : Mutation h k changed_) (remaining : Finset ℕ) :
    Kept (sheltered h changed_ remaining) (region k remaining) := by
  intro i row rd
  rw [sheltered,mask_lookup] at rd
  split at rd
  · contradiction
  rename_i away
  simp only [region,mask_lookup,Arena.project_lookup,step.outside _ away] at rd ⊢
  exact rd

structure Panel (c P : Config) (m : Fleet) (fb : Row) (h : Rows 6) (page : ℕ→ℕ) (x : Leaf)
    (height : ℕ) (parent : Tier (height+2)) (a : Layout) (f : Shell) (pin_ : Ports) (A : Finset ℕ)
    (src_ : Item ℕ → Ports → ℕ → Prop) (changed_ remaining above : Finset ℕ) : Prop where
  canonical : NavigationTraversal.Canonical (namedStore c page (height+1) parent).dir
  page_ : f.page=c.page parent.1
  resident : f.page=page parent.1
  arity : f.arity=parent.2.arity
  houses : Houses h a f pin_ A
  reserved : Reserved P m h f.page a
  lay : Foot id src_ (Arena.project h) (namedStore c page (height+1) parent).dir pin_ A
  clear : Disjoint f.region A
  future : above ⊆ remaining
  room : f.region∪A ⊆ remaining
  apart : Disjoint (f.region∪A) above
  unchanged : Disjoint (f.region∪A) changed_
  protect : ∀i∈a.mask f.page,i∉changed_
  secondary : ∀i∈(m f.page).image.rows,i∉changed_
  others : Others c page x height parent src_ (Carry.slot (sheltered h changed_ remaining)) fb
    (sheltered h changed_ remaining)

theorem Panel.attach
    (panel : Panel c P m fb h page x height parent a f_ pin_ A src_ changed_ remaining above)
    (step : Mutation h (clean k trash) changed_)
    (same : (namedFocus c page x (height+1) parent).entry.data=elem.data)
    (fresh : NavigationBuildMachine.Bounds id (Carry.slot (region (clean k trash) remaining)) fb c.tag
      (region (clean k trash) remaining) elem) :
    Attached c P m fb k trash page x height parent a f_ pin_ A src_
      (Carry.slot (region (clean k trash) remaining)) (region (clean k trash) remaining) elem := by
  have kept (i) (hit : i∈f_.region∪A) : (view k trash).lookup i=(Arena.project h).lookup i := by
    simp only [view,Arena.project_lookup,step.outside _ (Finset.disjoint_left.mp panel.unchanged hit)]
  have base := panel.houses
  have faced := base.face.move (k:=view k trash) (fun i hi => kept i (Finset.mem_union_left _ hi))
  refine ⟨panel.canonical,panel.page_,panel.arity,⟨base.desc,base.header,faced,base.group,base.low,base.high⟩,
    ⟨?_,panel.reserved.private_,?_⟩,panel.lay.move (fun i hi => kept i (Finset.mem_union_right _ hi))
      (fun _ _ _ _ hi => hi),same,Patch.trim,?_,panel.clear,?_,fresh⟩
  · apply panel.reserved.physical.transport (fun i hi => step.outside _ (panel.protect i hi))
      (fun i hi => step.outside _ (panel.secondary i hi))
    intro i at_ v rd
    have eq := Word.ptr.inj (Option.some.inj (at_.symm.trans base.mark))
    subst i
    exact (kept _ (by simp [Patch.Shell.region,Patch.Shell.anchors])).trans rd
  · intro i at_
    apply panel.reserved.tip i
    have off := panel.protect a.descriptor (by simp [Layout.mask])
    simpa only [Shield.marker,step.outside _ off] using at_
  · rw [region,mask_keys]
    exact Finset.sdiff_disjoint.mono_right panel.room
  · intro z hz v arg mem
    exact pin_lift (panel.others z hz v arg mem) (sheltered_pass step remaining)

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
