module

public import DCH.Hull.ChartBucketRisePatchRoute
public import DCH.Hull.ChartBucketRisePatchFitScheduledPlan
import Mathlib.Tactic

/-! Extract the exact child descriptors from a physical split and the sibling links from the protected parent page. -/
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


theorem tip_of_bound {z : Element} {base : Rows 4}
    (rd : Held (Arena.project h) z.data 3 (.ptr d))
    (small : Kept base (Arena.project h))
    (bounds : Bounds id slots fb c.tag base z) :
    Tip fb c.tag base d z := by
  obtain ⟨r,i,read,link,ref⟩ := bounds.indexed _ List.mem_cons_self
  have ptr : Held (Arena.project h) z.data 3 (.ptr i) := ⟨r,small _ _ read,link⟩
  obtain rfl := Word.ptr.inj (Carry.field_unique ptr rd)
  exact ⟨ref,Carry.to_slot bounds⟩

theorem region_kept (h : Rows 6) (used : Finset ℕ) :
    Kept (region h used) (Arena.project (F:=4) h) :=
  Patch.trim

theorem from_split {α : Type} {addr token : α→ℕ} {st : Sentinels.Symbolic.RecordKeys.Store α}
    {image n w} {tag : Point→ℕ}
    (pub : NavigationPublishSplit.Published addr token fb tag h p d hd image n ord nav st w) :
    Held (Arena.project h) p 3 (.ptr d) := by
  obtain ⟨row,rd,ptr⟩ := pub.resident.tip.field
  exact ⟨_,LeafPage.data (localKept _ ord _ _ rd),ptr⟩

structure ReturnPins (c : Config) (page : ℕ→ℕ) (s : Split.Log.Mem)
    (height : ℕ) (lhs rhs : Tier (height+1)) (d e : ℕ) : Prop where
  left : Held (Arena.project s.heap) (key c page (height+1) lhs).data 3 (.ptr d)
  right : Held (Arena.project s.heap) (key c page (height+1) rhs).data 3 (.ptr e)
  degree_ : s.reg 58=.scalar ((degree c.exponent:ℕ):ℝ)

theorem cut_pins {B : Finset ℕ} {p d : ℕ}
    (made : Cut c post epoch fb x z o a r u v slot A B l k' p d)
    (earlier : z.1<epoch.tree.fresh)
    (arg : u.reg 58=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ReturnPins c (Function.update c.page (epoch.tree.fresh+2) p) v 0
      (z.1,l) (epoch.tree.fresh+2,k') a.descriptor d := by
  obtain ⟨_,_,_,_,_,_,_,div⟩ := made.made
  refine ⟨?_,?_,(made.fixed_.saved 58 (by decide)).trans arg⟩
  · change Held _ (Function.update c.page (epoch.tree.fresh+2) p z.1) _ _
    rw [Function.update_of_ne (by omega : z.1≠epoch.tree.fresh+2)]
    exact from_split div.twins.left
  · change Held _ (Function.update c.page (epoch.tree.fresh+2) p (epoch.tree.fresh+2)) _ _
    rw [Function.update_self]
    exact from_split div.twins.right


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
