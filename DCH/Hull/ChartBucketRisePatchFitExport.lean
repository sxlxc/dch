module

public import DCH.Hull.ChartBucketRisePatchExpandRacked
import Mathlib.Tactic

/-! Rebase the entire physical return trace onto the actual post-registration heap and configuration. -/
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

theorem Restored.rebase {y : Tier (height+1)}
    (trace : Restored c m fb k source epoch.tree.fresh layout_ x n₀ origin updated height finalTree y)
    (layers : Layer c m own source epoch fb ids layout_ height finalTree)
    (ext : Expanded c post m b own k epoch.tree.fresh epoch.db) :
    Layer c m own source epoch fb ids layout_ n₀ origin ∧
      Restored post b fb k source (epoch.tree.fresh+2) layout_ x n₀ origin updated height finalTree y := by
  induction trace with
  | root => exact ⟨layers,.root⟩
  | @up n height parent z t y same active data _ ih =>
    obtain ⟨layer,rest⟩ := ih layers
    rw [Layer] at layer
    have old := layer.2.2.1.stored
    have room := ext.racked (parent:=updatedParent c x n parent z) old data active
    have fresh := ext.data (parent:=updatedParent c x n parent z) old data
    have focus_ : Carry.child post x (n+1) parent=Carry.child c x (n+1) parent := by
      simp only [Carry.child,Up.focus,ext.growth_.tag]
    have current : updatedParent post x n parent z=updatedParent c x n parent z := by
      simp only [updatedParent,Up.focus,ext.growth_.tag]
    rw [←current] at room fresh rest
    rw [←focus_] at same
    refine ⟨(retrace (Sentinels.Symbolic.powers c.tag) x layer.2.2.2 []).1,?_⟩
    rw [←focus_]
    exact .up same room fresh rest

structure InPlace (c post : Config) (m b : Fleet) (own source : Rows 6) (epoch : Epoch)
    (fb : Row) (height : ℕ) (t y : Tier (height+1)) (layout_ : ℕ→Layout) (x : Leaf)
    (h k : Rows 6) : Prop where
  flight : Flight post b epoch.db h k (c.page (bottom c x height t).1)
  links : ∀i∈epoch.tree.root.nodes,LinkedHead post k i
  expansion : Expanded c post m b own k epoch.tree.fresh epoch.db
  pointer : let z := bottom c x height t
    ∃l r' j ord nav side,
      fixed c epoch x z (order c x (height+1) t)=.one l ∧
      Writable post b k source fb (z.1,l) (Flat.updated (layout_ z.1) r' epoch j ord nav) ∧
      Display post b (mask k (images post b)) fb 1 (z.1,l) (.ptr side) ∧
      Restored post b fb k source (epoch.tree.fresh+2) layout_ x 0 z (z.1,l) height t y

theorem ReturnedFit.exported
    (fit_ : ReturnedFit c m own frame source epoch fb height nodeX ids layout_ x i before extra remaining dst')
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (old : Archive c own m epoch (frozen c m own) fb)
    (stable : Stream.Stable c own m epoch fb w)
    (keys : Preserves source (frozen c m own))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (agenda : Agenda c m own source epoch fb height nodeX ids layout_ x remaining) :
    ∃post b mid afterW r q u y,
      Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q ∧
      FitReturn c post m b own frame source epoch fb height nodeX y layout_ x before mid r u
        (RegisterMap.gather Up.mapRegs dst') remaining ∧
      InPlace c post m b own source epoch fb height nodeX y layout_ x u.heap (mask dst'.heap frame.keys) := by
  obtain ⟨post,b,mid,afterW,r,q,u,y,start_,made⟩ := fit_
  have data := made.commit start_ state eq degree_ old stable keys input agenda.apart
  have ext := start_.expanded eq data.flight
  obtain ⟨l,r',j,ord,nav,side,chosen,tab,view_,walk⟩ := data.pointer
  exact ⟨post,b,mid,afterW,r,q,u,y,start_,made,data.flight,data.links,ext,l,r',j,ord,nav,side,chosen,tab,view_,
    (walk.rebase state.layers ext).2⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
