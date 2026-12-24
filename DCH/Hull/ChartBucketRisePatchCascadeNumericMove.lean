module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericView
import Mathlib.Tactic

/-! Restrict the two physical directories to a sibling subheap, borrowing only visible child descriptors. -/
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
open PageEditMachine (keyRow descRow)
open QueryPageMachine (endpoint)
open BTree.Addressed.DirectoryMachine (Stored)
variable {h₀ h₁ h₂ : Rows 4} {lo hi root_ : ℕ}

namespace Numeric

theorem Independent.restrict
    (num : Independent (Arena.project h) p a st)
    (view_ : Room h fb tag p a st)
    (ptr_ : marker h a.descriptor=some (.ptr j))
    (same : ∀i∈envelope a p j,k.lookup i=h.lookup i)
    (common : Preserves k h)
    (children : ∀e∈PageCollectMachine.items st.dir,
      Bounds id (Carry.slot (Arena.project k)) fb tag (Arena.project k) e) :
    Room k fb tag p a st ∧ Independent (Arena.project k) p a st := by
  obtain ⟨f,pin,A,pg,arity,where_,side_,apart,lay⟩ := view_
  have area := where_.covers side_
  have mark_ := Word.ptr.inj (Option.some.inj (where_.mark.symm.trans ptr_))
  rw [pg,mark_] at area
  have same' (i) (hit : i∈envelope a p j) :
      (Arena.project (F:=4) k).lookup i=(Arena.project h).lookup i := by
    rw [Arena.project_lookup,same _ hit,←Arena.project_lookup]
  have face := where_.face.move (fun _ hit => same' _ (area (Finset.mem_union_left _ hit)))
  have supply : ∀e∈PageCollectMachine.items st.dir,∀u j,
      Pin id (Carry.slot (Arena.project h)) fb tag (Arena.project h) e u j →
      Pin id (Carry.slot (Arena.project k)) fb tag (Arena.project k) e u j :=
    fun _ he _ _ old => old.restrict (children _ he) (fun _ _ rd => rd) (NavigationSpliceRepack.projected common)
  refine ⟨⟨f,pin,A,pg,arity,⟨where_.desc,where_.header,face,where_.group,where_.low,where_.high⟩,
    side_,apart,lay.move (fun _ hi => same' _ (area (Finset.mem_union_right _ hi))) supply⟩,num.move ?_⟩
  apply transfer lay _ supply
  intro i hi
  apply same'
  simp only [localRows,List.mem_cons,List.mem_append] at hi
  simp only [envelope,Layout.mask,Finset.mem_insert,List.mem_toFinset,List.mem_cons,List.mem_append]
  tauto

end Numeric

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
