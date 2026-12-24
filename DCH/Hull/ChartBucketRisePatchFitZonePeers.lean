module

public import DCH.Hull.ChartBucketRisePatchFitBranch
import Mathlib.Tactic

/-! The physical list of siblings enumerates precisely the other logical child roots. Their address sets are disjoint from the edited child. -/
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

namespace SymbolicPath
theorem named_items {α : Type} (c : Config) (f : α→ℕ) (p : Sentinels.Symbolic.Page α) :
    PageCollectMachine.items (Page.named c.tag f p)=p.items.map (Item.named c.tag f) := by
  induction p <;> simp_all [PageCollectMachine.items,Page.named,Sentinels.Symbolic.Page.items]

theorem beside {α : Type} (fs : List (Sentinels.Symbolic.Page.Frame α)) (c : Config) (f : α→ℕ) :
    let ts := fs.map (Page.Frame.named c.tag f)
    ∃ls rs,prior ts=ls.map (Item.named c.tag f) ∧ following ts=rs.map (Item.named c.tag f) ∧
      ∀p,(Sentinels.Symbolic.Page.close fs p).ret.items=ls++(p.items++rs) := by
  induction fs with
  | nil => exact ⟨[],[],rfl,rfl,fun _ => (List.append_nil _).symm⟩
  | cons f₀ fs ih =>
    obtain ⟨ls,rs,a,b,wrap⟩ := ih
    cases f₀ with
    | left r =>
      refine ⟨ls,r.items++rs,a,?_,?_⟩
      · simp only [List.map_cons,Page.Frame.named,following,b,List.map_append,named_items]
      · intro p
        simp only [Sentinels.Symbolic.Page.close,wrap,Sentinels.Symbolic.Page.Frame.enclose,
          Sentinels.Symbolic.Page.link,Sentinels.Symbolic.Page.items,List.append_assoc]
    | right l =>
      refine ⟨ls++l.items,rs,?_,b,?_⟩
      · simp only [List.map_cons,Page.Frame.named,prior,a,List.map_append,named_items]
      · intro p
        simp only [Sentinels.Symbolic.Page.close,wrap,Sentinels.Symbolic.Page.Frame.enclose,
          Sentinels.Symbolic.Page.link,Sentinels.Symbolic.Page.items,List.append_assoc]

theorem entry_eq {ok : Tier n→Prop} {pg : Sentinels.Symbolic.Page (Tier n)}
    {e : Sentinels.Symbolic.Item (Tier n)} (well : Well n ok pg) (mem : e∈pg.items) :
    e=Sentinels.Symbolic.entry n e.data := by
  induction well with
  | tip =>
    obtain rfl := List.mem_singleton.mp mem
    cases n <;> rfl
  | link _ _ il ir => exact (List.mem_append.mp mem).elim il ir

theorem Clean.peer
    (clean : Clean epoch (height+1) parent)
    (hit : elem∈siblings c x height parent) :
    ∃e∈parent.2.dir.items,elem=key c c.page (height+1) e.data ∧
      List.Disjoint (nodes (height+1) (Carry.child c x (height+1) parent)) (nodes (height+1) e.data) := by
  have cached := clean.cached
  rw [Cached] at cached
  let z := Carry.child c x (height+1) parent
  obtain ⟨ls,rs,left_,right_,wrap⟩ :=
    beside (Up.focus c x (height+1) parent).path c (location c.page (height+1))
  have original : (Sentinels.Symbolic.Page.close (Up.focus c x (height+1) parent).path
      (.tip (Sentinels.Symbolic.entry (height+1) z))).ret=parent.2.dir :=
    (retrace (powers c.tag) x cached.2 []).2
  have parts : parent.2.dir.items=ls++Sentinels.Symbolic.entry (height+1) z::rs :=
    (congrArg Sentinels.Symbolic.Page.items original.symm).trans (wrap _)
  simp only [siblings,namedFocus,Page.Focus.named,left_,right_,←List.map_append] at hit
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hit
  have sub : e∈parent.2.dir.items := by
    rw [parts]
    simp only [List.mem_append,List.mem_cons] at mem ⊢
    tauto
  have unique := clean.unique
  rw [nodes,parts] at unique
  have dis := ((cluster_middle ls rs z).nodup_iff.mp (List.nodup_cons.mp unique).2).disjoint
  exact ⟨e,sub,congrArg (Item.named c.tag (location c.page (height+1))) (entry_eq cached.2 sub),
    fun _ left right => dis left (List.mem_flatMap.mpr ⟨_,mem,right⟩)⟩
end SymbolicPath

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
