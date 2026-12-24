module

public import DCH.Hull.ChartBucketRiseFleet
import Mathlib.Tactic

/-! Identify the split stores, output extents and the single event that
must be processed after a full root grows to height two. -/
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


def pair (epoch : Epoch) (z : Parent) (l h : Side) : Sentinels.Symbolic.Tree 2 :=
  Sentinels.Symbolic.pair epoch.tree.fresh (z.1,l) (epoch.tree.fresh+2,h)

def target (epoch : Epoch) (z : Parent) (x : Leaf) (l h : Side) : Sentinels.Symbolic.State :=
  let y := pair epoch z l h
  let prev := (stamped (terminal epoch x) (z.1,l)).tree.extents
  let sibling := Function.update prev (epoch.tree.fresh+2) (Sentinels.Symbolic.self 1 (epoch.tree.fresh+2,h))
  ⟨.live 2 y,epoch.tree.fresh+3,Function.update sibling epoch.tree.fresh (Sentinels.Symbolic.self 2 y)⟩

theorem states (root_ : epoch.tree.root=.live 1 z) (cached : Cached epoch.tree.extents 1 z)
    (fresh : (site c x z).entry.data.1≠epoch.tree.fresh+1) (older : z.1<epoch.tree.fresh)
    (dec : order c x 1 z=o) (miss : o≠.eq) (out : fixed c epoch x z o=.two l k') :
    Split.staged c epoch x={epoch with tree := target epoch z x l k'} ∧
      (Split.changed c epoch x).events=[event epoch z epoch.tree.fresh l k'] := by
  have batch := local_batch (epoch:=epoch) epoch.tree.fresh dec miss
  rw [out] at batch
  have writes := local_writes (epoch:=epoch) epoch.tree.fresh dec miss
  dsimp only at writes
  rw [batch] at writes
  simp only [Split.staged,Split.changed,Sentinels.Symbolic.put,root_,batch,writes,
    Sentinels.Symbolic.attach,Sentinels.Symbolic.writeRoots]
  let terms := Sentinels.Symbolic.publish epoch.tree.extents
    [Sentinels.Symbolic.self 0 (one epoch c x z o),Sentinels.Symbolic.self 0 (two epoch c x z o)]
  let y := pair epoch z l k'
  let sibling := Function.update terms (epoch.tree.fresh+2) (Sentinels.Symbolic.self 1 (epoch.tree.fresh+2,k'))
  have swap : Function.update sibling z.1 (Sentinels.Symbolic.self 1 (z.1,l)) =
      Function.update (stamped (terminal epoch x) (z.1,l)).tree.extents (epoch.tree.fresh+2)
       (Sentinels.Symbolic.self 1 (epoch.tree.fresh+2,k')) := by
    unfold sibling terms
    rw [terminal_updates cached fresh]
    funext i
    by_cases eq : i=z.1
    · rw [eq,Function.update_self,Function.update_of_ne (show z.1≠epoch.tree.fresh+2 by omega)]
      simp only [stamped,Function.update_self]
    · rw [Function.update_of_ne eq]
      by_cases hit : i=epoch.tree.fresh+2
      · rw [hit,Function.update_self,Function.update_self]
      rw [Function.update_of_ne hit,Function.update_of_ne hit]
      simp only [stamped,Function.update_of_ne eq]
  refine ⟨?_,rfl⟩
  change ({epoch with tree := ⟨.live 2 y,epoch.tree.fresh+3,
    Function.update (Function.update sibling z.1 (Sentinels.Symbolic.self 1 (z.1,l)))
      epoch.tree.fresh (Sentinels.Symbolic.self 2 y)⟩} : Epoch)=_
  rw [swap]
  rfl

theorem shapes (cached : Cached epoch.tree.extents 1 z)
    (full : 2*degree c.exponent≤z.2.arity) (out : fixed c epoch x z o=.two l k') :
    let es := entries c epoch x z o
    let g := degree c.exponent
    namedSide c l=(Sentinels.Symbolic.RecordKeys.Store.pack (lo c epoch x z o) (es.take g) g).ret ∧
    namedSide c k'=(Sentinels.Symbolic.RecordKeys.Store.pack (hi c epoch x z o) (es.drop g)
      (z.2.arity+1-g)).ret := by
  have eq := named (c:=c) (epoch:=epoch) cached x o
  rw [out] at eq
  unfold changed at eq
  rw [NavigationRepairFocus.overflow _ _ _ _ _ full] at eq
  exact BTree.Growth.two.inj eq.symm

theorem items (tag : post.tag=c.tag) (cached : Cached epoch.tree.extents 1 z)
    (full : 2*degree c.exponent≤z.2.arity) (pos : 0<degree c.exponent)
    (len : (entries c epoch x z o).length=z.2.arity+1) (out : fixed c epoch x z o=.two l k') (id_ : ℕ) :
    let es := entries c epoch x z o
    let g := degree c.exponent
    PageCollectMachine.items (store post (id_,l)).dir=es.take g ∧
      PageCollectMachine.items (store post (id_,k')).dir=es.drop g := by
  obtain ⟨left,right⟩ := shapes cached full out
  let g := degree c.exponent
  let es := entries c epoch x z o
  have ln : es.take g≠[] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_take,List.length_nil,g,es,len] at this
    omega
  have rn : es.drop g≠[] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_drop,List.length_nil,g,es,len] at this
    omega
  change PageCollectMachine.items (namedSide post l).dir=es.take g ∧
    PageCollectMachine.items (namedSide post k').dir=es.drop g
  have same (s) : namedSide post s=namedSide c s := by simp only [namedSide,tag]
  rw [same,same,left,right,NavigationCanonical.pack_items,NavigationCanonical.pack_items,
    ite_eq_right ln,ite_eq_right rn]
  exact ⟨rfl,rfl⟩

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
