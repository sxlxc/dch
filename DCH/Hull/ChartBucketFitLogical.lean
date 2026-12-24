module

public import DCH.Hull.ChartBucketFitArchive
import Mathlib.Tactic

/-! Match the physical fit to the symbolic insertion. Rewriting the
old terminal's unchanged extent amounts to an identity, regardless of
which side of that terminal receives the fresh leaf. -/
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

open Sentinels.Symbolic (powers)
def terminal (epoch : Epoch) (x : Leaf) := LeafPage.leaf (First.reserve epoch) x

theorem local_writes (parent : ℕ) (dec : order c x 1 z=o) (miss : o≠.eq) :
    let run := (Sentinels.Symbolic.growWrites (powers c.tag) (degree c.exponent) x parent (epoch.tree.fresh+1) 1 z).ret
    run.writes=Sentinels.Symbolic.writeRoots 1 run.batch.result
      [Sentinels.Symbolic.self 0 (one epoch c x z o),Sentinels.Symbolic.self 0 (two epoch c x z o)] := by
  rw [order_node,order_leaf] at dec
  cases o with
  | eq => contradiction
  | lt | gt => simp only [Sentinels.Symbolic.growWrites,dec,Sentinels.Symbolic.initial];rfl

theorem terminal_updates (cached : Cached epoch.tree.extents 1 z)
    (fresh : (site c x z).entry.data.1≠epoch.tree.fresh+1) :
    Sentinels.Symbolic.publish epoch.tree.extents
      [Sentinels.Symbolic.self 0 (one epoch c x z o),Sentinels.Symbolic.self 0 (two epoch c x z o)]=
      (terminal epoch x).tree.extents := by
  let y := (site c x z).entry.data
  rw [Cached] at cached
  have ext_ : epoch.tree.extents y.1=Sentinels.Symbolic.self 0 y :=
    (retrace (powers c.tag) x cached.2 []).1
  have update {f : ℕ→Sentinels.Symbolic.Site} (eq : f y.1=Sentinels.Symbolic.self 0 y) :
      Function.update f y.1 (Sentinels.Symbolic.self 0 y)=f := by
    funext j
    by_cases hit : j=y.1
    · rw [hit,Function.update_self,eq]
    · rw [Function.update_of_ne hit]
  by_cases lt : o=.lt
  · simp only [one,two,lt,↓reduceIte,Sentinels.Symbolic.publish]
    change Function.update (Function.update epoch.tree.extents y.1 (Sentinels.Symbolic.self 0 y))
      (epoch.tree.fresh+1) _=_
    rw [update ext_];rfl
  · simp only [one,two,lt,↓reduceIte,Sentinels.Symbolic.publish]
    change Function.update (terminal epoch x).tree.extents y.1 (Sentinels.Symbolic.self 0 y)=_
    apply update
    simp only [terminal,LeafPage.leaf,LeafPage.tree,First.reserve]
    rw [Function.update_of_ne (show y.1≠epoch.tree.fresh+1 from fresh)]
    exact ext_

theorem inserted (root_ : epoch.tree.root=.live 1 z) (cached : Cached epoch.tree.extents 1 z)
    (fresh : (site c x z).entry.data.1≠epoch.tree.fresh+1)
    (dec : order c x 1 z=o) (miss : o≠.eq) (fit_ : fixed c epoch x z o=.one l) :
    Split.inserted c epoch x=stamped (terminal epoch x) (z.1,l) := by
  have batch := local_batch (epoch:=epoch) epoch.tree.fresh dec miss
  rw [fit_] at batch
  have writes := local_writes (epoch:=epoch) epoch.tree.fresh dec miss
  dsimp only at writes
  rw [batch] at writes
  simp only [Split.inserted,Sentinels.Symbolic.insertKey,Sentinels.Symbolic.put,root_,batch,writes,Sentinels.Symbolic.attach,Sentinels.Symbolic.writeRoots,Sentinels.Symbolic.splits]
  change ({epoch with tree := ⟨.live 1 (z.1,l),epoch.tree.fresh+2,
    Function.update (Sentinels.Symbolic.publish epoch.tree.extents
      [Sentinels.Symbolic.self 0 (one epoch c x z o),Sentinels.Symbolic.self 0 (two epoch c x z o)])
      z.1 (Sentinels.Symbolic.self 1 (z.1,l))⟩} : Epoch)=_
  rw [terminal_updates cached fresh]
  rfl

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
