module

public import DCH.Hull.ChartBucketRisePatchFitCached
import Mathlib.Tactic

/-! At every height, the physical page modified by the bottom splice differs from every terminal. -/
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

theorem Display.terminal_page
    (ready : Display c m h fb n tX w)
    (cached : Cached out.tree.extents n tX)
    (mem : i∈nodes n tX)
    (leaf : (out.tree.extents i).height=0) :
    ∃v,h.lookup (c.page i)=some v ∧ v 0=.nil := by
  induction n generalizing w with
  | zero =>
    obtain rfl := List.mem_singleton.mp mem
    rw [Display] at ready
    obtain ⟨_,rd,tip,_⟩ := ready.2.page
    exact ⟨_,rd,tip⟩
  | succ n ih =>
    rw [Display] at ready
    rw [Cached] at cached
    rcases List.mem_cons.mp mem with rfl|lower
    · have eq : out.tree.extents tX.1=Sentinels.Symbolic.self (n+1) tX := cached.1
      rw [eq] at leaf
      exact False.elim (Nat.succ_ne_zero _ leaf)
    obtain ⟨e,hit,sub⟩ := List.mem_flatMap.mp lower
    obtain ⟨_,child_⟩ := ready.2.2 _ hit
    exact ih child_ (well_item cached.2 hit) sub

theorem Display.reopen_at
    (ready : Display c m h fb n tX w) (j : ℕ) :
    Display (reopen c j) m h fb n tX w := by
  induction n generalizing w with
  | zero =>
    rw [Display] at ready ⊢
    exact ⟨ready.1,ready.2.live,ready.2.page,ready.2.use⟩
  | succ n ih =>
    rw [Display] at ready ⊢
    obtain ⟨linked,⟨side,rfl,raw⟩,children⟩ := ready
    refine ⟨linked,⟨side,rfl,raw.numeric,raw.historical,raw.edge⟩,?_⟩
    intro e he
    obtain ⟨_,child_⟩ := children _ he
    exact ⟨_,ih child_⟩

theorem SymbolicPath.Snapshot.includes
    (info : Snapshot post epoch out height yT)
    (growth_ : Growth c post (epoch.tree.fresh+1))
    (all_ : ∀i,c.active i → i∈epoch.tree.root.nodes) :
    ∀i,post.active i → i∈nodes (height+1) yT := by
  intro i live
  have hi : i∈out.tree.root.nodes := info.names.mem_iff.mpr
    (List.mem_cons.mpr (((growth_.active _).mp live).imp_right (all_ i)))
  rw [info.root_,Sentinels.Symbolic.Root.nodes] at hi
  exact hi

theorem InPlace.leafHeaders
    (done : InPlace c post m b own source epoch fb height nodeX yT layout_ x h k)
    (info : Snapshot post epoch out height yT)
    (all_ : ∀i,c.active i → i∈epoch.tree.root.nodes)
    (live : c.active (bottom c x height nodeX).1)
    (ready : Display post b (mask k (images post b)) fb (height+1) yT w) :
    LeafHeaders post b h k out := by
  obtain ⟨_,_,_,_,_,_,_,_,view_,_⟩ := done.pointer
  rw [Display] at view_
  obtain ⟨_,_,bound⟩ := view_.2.1
  obtain ⟨_,_,rd,ptr,_⟩ := bound.numeric
  rw [done.expansion.growth_.address _ live] at rd
  apply done.flight.leaves
  intro i active leaf eq
  obtain ⟨_,read,tip⟩ := ready.terminal_page (out:=out) info.cached
    (info.includes done.expansion.growth_ all_ _ active) leaf
  rw [eq] at read
  obtain rfl := Option.some.inj (rd.symm.trans read)
  exact Word.noConfusion (ptr.symm.trans tip)

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
