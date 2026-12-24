module

public import DCH.Hull.ChartBucketRisePatchTrioNodes
import Mathlib.Tactic

/-! The first actual root split initializes the same representation consumed by repeated search and insertion. -/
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

variable {ids : Finset ℕ} {layout_ : ℕ→Layout} {marks : ℕ→ℕ}
    {left right : Parent} {mk ml mr : ℕ}

variable (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
    ord nav ord' nav' names)

def Internal (i : ℕ) : (height : ℕ) → Tier (height+1) → Prop
  | 0,z => i=z.1
  | n+1,t => i=t.1 ∨ ∃e∈t.2.dir.items,Internal i n e.data

def Assigned (ids : Finset ℕ) (height : ℕ) (t : Tier (height+1)) :=
  ∀i∈ids,Internal i height t

theorem pair_assigned (i : ℕ) (left right : Parent) :
    Assigned {i,left.1,right.1} 1 (Sentinels.Symbolic.pair i left right) := by
  intro j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with hit|hit|hit
  · exact Or.inl hit
  · exact Or.inr ⟨_,List.mem_cons_self,hit⟩
  · exact Or.inr ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,hit⟩

include all_
theorem trio_stored
    (seed_ : Seeded post epoch fb z l k' p names dst (frame.keys∪images post b))
    (ptr : u.reg 45=.ptr (c.page z.1)) (count : u.reg 26=.scalar ((degree c.exponent:ℕ):ℝ))
    (rightCount : u.reg 48=.scalar ((z.2.arity+1-degree c.exponent:ℕ):ℝ))
    (cached : Cached epoch.tree.extents 1 z)
    (full : 2*degree c.exponent≤z.2.arity) (pos : 0<degree c.exponent)
    {time peak} (exec : Rise.divide.Runs u v time peak)
    (clear : ∀i,marker u.heap a.descriptor=some (.ptr i) → i∉source.keys)
    (tab : Table c h source fb z a)
    (finite : ∀i,c.active i → i<epoch.tree.fresh) (root_ : epoch.tree.root=.live 1 z)
    (active : ∀i,c.active i → i∈epoch.tree.root.nodes)
    (fresh : (site c x z).entry.data.1≠epoch.tree.fresh+1)
    (dec : order c x 1 z=o) (miss : o≠.eq) (rate : post.exponent=c.exponent) :
    ∃t ids layout_ marks,
      StoredTree P b' (mask dst.heap frame.keys) source (Split.staged P epoch x) fb ids layout_ marks 1 t ∧ Assigned ids 1 t := by
  obtain ⟨marks,design,standing⟩ := trio_standing all_ seed_ ptr count rightCount cached full pos exec clear
  obtain ⟨_,support⟩ := pair_support all_ seed_ ptr count rightCount cached full pos exec
  have older := all_.ln.earlier
  have limit (i) (hi : P.active i) : i<epoch.tree.fresh+3 := by
    rw [all_.ln.active,all_.st.g.active] at hi
    rcases hi with rfl|rfl|rfl|old
    · omega
    · omega
    · omega
    · have := finite i old;omega
  obtain ⟨left,right⟩ := checks tab cached finite older full all_.made.outcome limit
  rw [(all_.staged root_ cached fresh dec miss rate).1]
  have later := establish (epoch:={epoch with tree:=target epoch z x l k'}) rfl all_.root_ (Function.update_self ..)
    older.ne' (by change epoch.tree.fresh≠epoch.tree.fresh+2;omega)
    (by change z.1≠epoch.tree.fresh+2;omega) left right (crown all_ cached full pos) support
  refine ⟨_,_,_,marks,⟨later.1,design,standing,?_⟩,pair_assigned _ _ _⟩
  intro i hit
  apply SymbolicPath.divided_nodes cached full all_.made.outcome
  rw [all_.ln.active,all_.st.g.active] at hit
  rcases hit with hi|hi|hi|old
  · exact List.mem_cons.mpr (Or.inl hi)
  · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl hi))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl hi)))
  have seen := active _ old
  rw [root_] at seen
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ seen))

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
