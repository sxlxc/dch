module

public import DCH.Hull.ChartBucketRisePatchTrioTop
import Mathlib.Tactic

/-! Membership of all old vertices and the three new identifiers in the symbolic split result. -/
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

open Sentinels.Symbolic (nodes)

namespace SymbolicPath
theorem packed_subset {α : Type} (a b : Sentinels.Symbolic.Item α)
    (xs : List (Sentinels.Symbolic.Item α)) (g len : ℕ) :
    xs⊆(Sentinels.Symbolic.Store.pack a (xs.take g) g).ret.dir.items++
        (Sentinels.Symbolic.Store.pack b (xs.drop g) len).ret.dir.items := by
  rw [pack_items,pack_items]
  have split : xs⊆xs.take g++xs.drop g := by simp
  intro e he
  rcases List.mem_append.mp (split he) with low|high
  · rw [ite_eq_right (List.ne_nil_of_mem low)]
    exact List.mem_append_left _ low
  · rw [ite_eq_right (List.ne_nil_of_mem high)]
    exact List.mem_append_right _ high

theorem divided_nodes
    (cached : Cached epoch.tree.extents 1 z)
    (full : 2*degree c.exponent≤z.2.arity)
    (result : fixed c epoch x z o=.two l k') :
    let i := epoch.tree.fresh
    i::(i+2)::(i+1)::nodes 1 z ⊆ nodes 2 (Sentinels.Symbolic.pair i (z.1,l) (i+2,k')) := by
  rw [Cached] at cached
  obtain ⟨ls,rs,prior_,after_⟩ := contexts c x (t:=z) cached.2
  let a := Sentinels.Symbolic.entry 0 (one epoch c x z o)
  let b := Sentinels.Symbolic.entry 0 (two epoch c x z o)
  have both : ls++a::b::rs⊆l.dir.items++k'.dir.items := by
    have seq : (Sentinels.Symbolic.Page.close (site c x z).path
        (Sentinels.Symbolic.Page.link (.tip a) (.tip b))).ret.items=ls++a::b::rs :=
      after_ (.link (.tip a) (.tip b))
    simp only [fixed,Sentinels.Symbolic.Store.repair,Nat.not_lt.mpr full,↓reduceIte,
      BTree.Growth.two.injEq] at result
    obtain ⟨rfl,rfl⟩ := result
    refine List.Subset.trans ?_ (packed_subset _ _ _ _ _)
    rw [collect_items,List.append_nil,seq]
  have actual : cluster 0 (ls++a::b::rs)⊆cluster 0 l.dir.items++cluster 0 k'.dir.items := by
    unfold cluster
    rw [←List.flatMap_append]
    intro j hj
    obtain ⟨e,he,mem⟩ := List.mem_flatMap.mp hj
    exact List.mem_flatMap.mpr ⟨e,both he,mem⟩
  have perm : (cluster 0 (ls++a::b::rs)).Perm
      ((epoch.tree.fresh+1)::cluster 0 z.2.dir.items) := by
    rw [prior_]
    refine (cluster_middle ls (b::rs) _).trans ((List.Perm.cons _ (cluster_middle ls rs _)).trans
      (List.Perm.trans ?_ (List.Perm.cons _ (cluster_middle ls rs _).symm)))
    unfold one two
    split
    · exact List.Perm.refl _
    · exact List.Perm.swap ..
  have supply : (epoch.tree.fresh+1)::cluster 0 z.2.dir.items⊆cluster 0 l.dir.items++cluster 0 k'.dir.items :=
    fun _ hit => actual (perm.symm.subset hit)
  dsimp only
  intro j hj
  simp only [Sentinels.Symbolic.pair,Sentinels.Symbolic.Page.link,nodes,Sentinels.Symbolic.Page.items,
    List.singleton_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_cons,List.mem_append]
  change j∈epoch.tree.fresh::(epoch.tree.fresh+2)::(epoch.tree.fresh+1)::z.1::cluster 0 z.2.dir.items at hj
  have give : j∈(epoch.tree.fresh+1)::cluster 0 z.2.dir.items →
      j∈cluster 0 l.dir.items++cluster 0 k'.dir.items := fun h => supply h
  simp only [cluster,List.mem_append,List.mem_cons] at hj give
  tauto

end SymbolicPath

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
