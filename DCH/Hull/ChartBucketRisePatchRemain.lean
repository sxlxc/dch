module

public import DCH.Hull.ChartBucketRisePatchPending
public import DCH.Hull.ChartBucketRisePatchRepair
import Mathlib.Tactic

/-! Recover the complete physical ancestor stack after fixing the bottom page, both for a splice and for a split. -/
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
variable {ids : Finset ℕ} {layout_ : ℕ→Layout}

open HierarchySeekMachine.Headers (Managed)

variable {before mid afterW : Seek.Full} {extra : Fin 16→Word}
local notation "ξ" => NavigationRoute.port

theorem Fixed.outside (made : Fixed c post epoch fb x z o a r u v (b (c.page z.1)) A) :
    Preserves (a.kept (c.page z.1) u.heap) v.heap := by
  rcases made.result with ⟨_,l,j,ord,nav,side,lo,hi,root,one⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,two⟩
  · exact fun _ _ rd => (updated a r epoch j ord nav).subset _ _ _ _ (one.made.keep _ _ rd)
  · exact two.full

theorem Fixed.ancestors
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (made : let z := bottom c x height nodeX
      Fixed c post epoch fb x z (order c x (height+1) nodeX) (layout_ z.1) r u v (b (c.page z.1)) A) :
    let z := bottom c x height nodeX
    let ext := mask mid.heap own.keys
    ∃next rest, Path c m own source epoch fb ids layout_ x 0 z next rest height nodeX ∧
      Preserves ext v.heap ∧
      Managed (Locate.addr c) (Arena.project ext)
        (Insert.insert (Registry.Native.fresh before.heap) before.heap.keys) (v.reg 56) rest := by
  have sub : Preserves own before.heap := by rw [eq];exact First.retain _ _
  let z := bottom c x height nodeX
  have frame_ := start_.stage.frame_.kept
  have ext : Preserves (mask mid.heap own.keys) afterW.heap := by
    rw [show afterW.heap=u.heap from start_.returned.heap.symm]
    exact fun _ _ rd => (layout_ z.1).subset _ _ _ _ (frame_ _ _ rd)
  obtain ⟨next,tail,path,_,_,logical⟩ := Ancestor.path state x
  have raw := start_.stored.pending (Payload.kept sub) ext (start_.entered.degree.trans degree_) path
  refine ⟨next,tail,logical,fun _ _ rd => made.outside _ _ (frame_ _ _ rd),?_⟩
  rw [made.saved 56 (by decide)]
  exact raw

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
