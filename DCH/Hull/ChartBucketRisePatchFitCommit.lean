module

public import DCH.Hull.ChartBucketRisePatchFitDisplay
import Mathlib.Tactic

/-! Complete the selected-page return at any height and expose the old page links in the new registry. -/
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

theorem Begun.linked
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (eq : before.heap=own ∪ frame)
    (stable : Stream.Stable c own m epoch fb w)
    (archive : Archive c own m epoch (frozen c m own) fb)
    (mem : j∈epoch.tree.root.nodes) :
    LinkedHead post u.heap j := by
  have g := start_.stage.g
  have live := archive.index.routing.active _ mem
  obtain ⟨v,rd,back⟩ := stable.index.links _ mem
  refine ⟨(g.active _).mpr (Or.inr live),v,?_,?_⟩
  · rw [g.address _ live];exact (start_.pass eq).2 _ _ rd
  · rw [g.back _ live];exact back

structure Commit (c post : Config) (m b : Fleet) (source : Rows 6) (epoch : Epoch)
    (fb : Row) (height : ℕ) (t y : Tier (height+1)) (layout_ : ℕ→Layout) (x : Leaf)
    (h k : Rows 6) : Prop where
  flight : Flight post b epoch.db h k (c.page (bottom c x height t).1)
  links : ∀i∈epoch.tree.root.nodes,LinkedHead post k i
  pointer : let z := bottom c x height t
    ∃l r' j ord nav side,
      fixed c epoch x z (order c x (height+1) t)=.one l ∧
      Writable post b k source fb (z.1,l) (Flat.updated (layout_ z.1) r' epoch j ord nav) ∧
      Display post b (mask k (images post b)) fb 1 (z.1,l) (.ptr side) ∧
      Restored c m fb k source epoch.tree.fresh layout_ x 0 z (z.1,l) height t y

theorem FitReturn.commit {y : Tier (height+1)}
    (made : FitReturn c post m b own frame source epoch fb height nodeX y layout_ x before mid r u dst remaining)
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (old : Archive c own m epoch (frozen c m own) fb)
    (stable : Stream.Stable c own m epoch fb w)
    (keys : Preserves source (frozen c m own))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (apart : let z := bottom c x height nodeX
      Separate c own source fb z (layout_ z.1) remaining) :
    Commit c post m b source epoch fb height nodeX y layout_ x u.heap (mask dst.heap frame.keys) := by
  have final_ := made.flight start_ state eq degree_
  obtain ⟨v,l,_,_,call,_,_,edit,_,later,walk⟩ := made.restored
  obtain ⟨r',j,ord,nav,_,_,_,_,record_⟩ := start_.fit_page eq old keys input apart edit call
  have sub := area_inside (mid:=mid) (own:=own) (remaining:=remaining) start_.image_le
  have mem : (bottom c x height nodeX).1∈epoch.tree.root.nodes := by
    rw [state.root_]
    exact (bottom_valid x state.layers.cached).1
  have link := start_.linked eq stable old mem
  have tab := fit_writable start_.stage record_ later sub final_ made.reclaimed.keys
  obtain ⟨side,ready⟩ := fit_display start_.stage record_ later sub final_ link
  exact ⟨final_,fun _ hit => final_.linked (start_.linked eq stable old hit),
    l,r',j,ord,nav,side,record_.one.outcome,tab,ready,walk⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
