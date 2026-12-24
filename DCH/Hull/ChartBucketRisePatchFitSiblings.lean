module

public import DCH.Hull.ChartBucketRisePatchFitTransfer
import Mathlib.Tactic

/-! Untouched siblings use the old read footprint. Only the selected branch receives a new directory. -/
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

def Bypassed (c : Config) (m : Fleet) (h : Rows 6) (fb : Row) (x : Leaf) :
    (height : ℕ) → Tier (height+1) → Prop
  | 0,_ => True
  | n+1,t =>
    let z := Carry.child c x (n+1) t
    (∀e∈t.2.dir.items,e.data.1≠z.1 → ∃w,Display c m h fb (n+1) e.data w) ∧
    Bypassed c m h fb x n z

theorem Bypassed.move
    (shown : Bypassed c m h fb x height nodeX) (old : FleetHeaders c m h)
    (new_ : FleetHeaders post b k) (grow_ : Growth c post i) (keep : Preserves h k) :
    Bypassed post b k fb x height nodeX := by
  induction height with
  | zero => exact trivial
  | succ n ih =>
    have eq : Carry.child post x (n+1) nodeX=Carry.child c x (n+1) nodeX := by
      simp only [Carry.child,Up.focus,grow_.tag]
    rw [Bypassed] at shown ⊢
    rw [eq]
    refine ⟨?_,ih shown.2⟩
    intro e he ne
    obtain ⟨_,child⟩ := shown.1 _ he ne
    exact ⟨_,child.move old new_ grow_ keep⟩

structure OnPath (c : Config) (m : Fleet) (h : Rows 6) (epoch : Epoch) (fb : Row)
    (x : Leaf) (height : ℕ) (t : Tier (height+1)) : Prop where
  clean : SymbolicPath.Clean epoch height t
  linked : ∀i∈nodes (height+1) t,LinkedHead c (mask h (images c m)) i
  covered : Bypassed c m (mask h (images c m)) fb x height t

theorem OnPath.down
    (old : OnPath c m h epoch fb x (height+1) parent) :
    OnPath c m h epoch fb x height (Carry.child c x (height+1) parent) := by
  have cached := old.clean.cached
  rw [Cached] at cached
  have children := old.covered
  rw [Bypassed] at children
  refine ⟨old.clean.down x c,?_,children.2⟩
  exact fun i hi => old.linked _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨_,(focus_item c x cached.2 []).1,hi⟩))

theorem OnPath.up
    (old : OnPath c m h epoch fb x (height+1) parent)
    (page_ : Racked c m h fb height (updatedParent c x height parent yT) a)
    (data : Data c m h source fb first height (updatedParent c x height parent yT) a)
    (shown : Display c m (mask h (images c m)) fb (height+1) yT w) :
    ∃w',Display c m (mask h (images c m)) fb (height+2) (updatedParent c x height parent yT) w' := by
  have cached := old.clean.cached
  rw [Cached] at cached
  obtain ⟨siblings,prev,_,others⟩ := SymbolicPath.contexts_nodes c x (parent:=parent) cached.2 yT
  obtain ⟨side,view_⟩ := page_.directoryAt data
  have children := old.covered
  rw [Bypassed] at children
  refine ⟨.ptr side,?_⟩
  rw [Display]
  refine ⟨old.linked _ List.mem_cons_self,⟨side,rfl,view_⟩,?_⟩
  intro e he
  rcases others e he with rfl|⟨prior_,belongs⟩
  · exact ⟨_,shown⟩
  have dis := (List.nodup_cons.mp (prev.nodup_iff.mp old.clean.unique)).2.disjoint
  exact children.1 _ prior_ (fun eq => dis List.mem_cons_self
      (eq ▸ belongs e.data.1 List.mem_cons_self))

theorem Restored.display
    (trace : Restored c m fb k source first layout_ x n₀ origin updated height nodeX yT)
    (old : OnPath c m k epoch fb x height nodeX) :
    OnPath c m k epoch fb x n₀ origin ∧
    (∀w,Display c m (mask k (images c m)) fb (n₀+1) updated w →
      ∃w',Display c m (mask k (images c m)) fb (height+1) yT w') := by
  induction trace with
  | root => exact ⟨old,fun _ v => ⟨_,v⟩⟩
  | up _ page_ data _ ih =>
    obtain ⟨prior_,later⟩ := ih old
    refine ⟨prior_.down,?_⟩
    intro w shown
    obtain ⟨_,built⟩ := prior_.up page_ data shown
    exact later _ built

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
