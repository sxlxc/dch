module

public import DCH.Hull.ChartBucketRisePatchCascadeUnwind
public import DCH.Hull.ChartBucketRisePatchPortExact
import Mathlib.Tactic

/-! Both kinds of structural return agree with the root and event order of symbolic endpoint insertion. -/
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

open Split.Log (Raw Region)
variable {ev : Sentinels.Symbolic.Event} {events : List Sentinels.Symbolic.Event}
    {tag : Point→ℕ}
variable {marks : ℕ→ℕ}

variable {yT : Tier (height+1)}

def Receipt (c : Config) (m : Fleet) (fb : Row) (epoch : Epoch) (x : Leaf)
    (dst : Split.Log.Mem) (frame : Rows 6) :=
  ∃page cursor n t,
    (Split.changed c epoch x).state.root=.live (n+1) t ∧
    dst.reg 45=.ptr (page t.1) ∧ Agree c epoch.tree.fresh page ∧
    Raw page c.tag (mask dst.heap (frame.keys∪images c m)) fb (dst.reg 57) cursor (Split.changed c epoch x).events

theorem Closed.receipt
    (root_ : epoch.tree.root=.live (height+1) nodeX)
    (old : Closed c m fb epoch x height nodeX dst frame) :
    Receipt c m fb epoch x dst frame := by
  let b := Carry.grow c x epoch.tree.fresh epoch.tree.fresh (height+1) nodeX
  have events : (Split.changed c epoch x).events=b.ret.batch.events := by
    simp only [Split.changed,Sentinels.Symbolic.put,root_];rfl
  rw [Receipt,events]
  rcases old with ⟨y,page,cursor,one,_,addr,log⟩ | ⟨l,r,page,v,p,d,hd,cs,ord,nav,two,same,built,log⟩
  · refine ⟨page,cursor,height,y,?_,addr,log.agree,log.raw⟩
    simp only [Split.changed,Sentinels.Symbolic.put,root_]
    unfold growth grow at one
    rw [one]
  · refine ⟨page,.ptr p,height+1,Sentinels.Symbolic.pair epoch.tree.fresh l r,?_,?_,log.agree,log.raw⟩
    · simp only [Split.changed,Sentinels.Symbolic.put,root_]
      unfold growth grow at two
      rw [two]
    · exact built.ptr.trans (congrArg Word.ptr same.symm)

theorem close_fit
    (made : FitReturn c post m b own frame source epoch fb height nodeX yT layout_ x before mid r u dst remaining)
    (small : (bottom c x height nodeX).2.arity<2*degree c.exponent) :
    Closed c m fb epoch x height nodeX dst frame := by
  have none := (InPlacePort.tree_events c epoch x epoch.tree.fresh nodeX).mpr (Or.inr small)
  exact Or.inl ⟨yT,c.page,.nil,made.ascended.output,made.ascended.root_.symm,made.ascended.reg,
    (fun _ _ => rfl),⟨later _ _ _ _ _ _,by rw [none];simp⟩,
    by rw [none];exact made.ascended.log⟩


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
