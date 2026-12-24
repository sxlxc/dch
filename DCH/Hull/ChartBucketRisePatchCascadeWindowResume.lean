module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowMaintain
import Mathlib.Tactic

/-! Restore the level state and occurrence handles with the separate owner-label writes accounted for. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
open PointerMachine HeapFrame Parametric Outer Catalog Kinetic Epoch.Group Group.Native IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
open IntervalTree.BucketMemory.Native.Historical (Preserves)
open scoped Classical
namespace Marker
variable {g : Point → ℕ} {ps xs ys : List Point} {p q : Point} {c : Config}
  {w frame book next after : Rows 6} {s t : Desk} {piece : Piece} {pieces_ : List Piece}
  {head_ tag : Word} {fb : Fallback} {x : Fin 6 → Word}

open Writer.Window (PatchAt CursorAt)
open Buckets.PairPage (mask)
open JoinDelete (newlyVisible)
open Buckets.Packet (LineStack)
open Kinetic.Tournament
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {D : ℕ → ℕ} {V : Type} {hp : VerticalHeap V D} {j : ℕ}
  {v : Tagged hs hp j} {live : p∈v.data.live} {big : 256≤j}
  {before after_ : List Point} {A : Finset ℕ} {origin : Desk}

open Merger.Physical.SourceSplice (nextAt Links)
variable {m : Rows 6} {loc : Point → ℕ} {H : Rows 9} {mate : ℕ → ℕ}
  {d : JoinDelete.Physical.Directory} {S : Finset Point} {root : Word}
  {cell : Merger.Physical.Cell} {cs : List Merger.Physical.Cell} {is : List ℕ}

variable {db : Slot.Table (epochHeight j)} {ids : List ℕ}
  {z k : Rows 6} {u : Desk}

open SingletonEdit Grove Upward
open Merger.Physical.SourceSplice (Thread)
open Solo (PlacedReport original_node changed after_chain return_card LinkedRoot Unmoved)
variable {nextMate : ℕ → ℕ} {node : ℕ} {K : Rows 9} {b : Rows 6}
  {X : List Merger.Physical.Cell}

variable {evidence : Prop} {ρ : Word}

open ChainTree
variable {r : Route (epochHeight j)} {mid : Rows 6}

theorem pins_preserved (old : Pins v db g book m H d) (edit : Change book next is) :
    Pins v db g next m H d := by
  intro r hr q x hx
  obtain ⟨row,rd,slot,ptr⟩ := old _ hr q _ hx
  obtain ⟨y,now,same⟩ := edit.keep _ _ rd
  exact ⟨y,now,(same 0 (by decide)).trans slot,(same 1 (by decide)).trans ptr⟩

theorem restore_pins
    (route : Routed v p big live c d db ids m b w H mate fb g book frame s evidence)
    (ptr : s.reg 1=.ptr node)
    (receipt : Cleanup.Arrival m d p H node (removedLines v p live) s t K)
    (others_ : Unmoved v p live d db m H K)
    (dir : Directory c g book frame (v.erase p big live).ret.data.live)
    (written : PlacedReport d K node (removedLines v p live) p g
      (.ptr (db.addr (Slot.target v p live))) book next) :
    Pins (v.erase p big live).ret db g next m K d := by
  obtain ⟨ranks,_,others⟩ := erase_order v p big live
  intro r hr q
  have priorRank := hr
  rw [ranks] at priorRank
  by_cases target : r=Slot.target v p live
  · subst r
    obtain ⟨root,eq⟩ := original_node route.path.entered ptr
    have same : q.node=node := (Word.ptr.inj (q.handle.symm.trans root.handle)).trans eq
    exact route.placed ptr receipt dir written (same ▸ q.thread)
  obtain ⟨i,A,addr,family,kept⟩ := others_ r priorRank target
  have cells := same_root q (kept.rootAt addr) rfl
    (congrArg (fun b : Block rep => UpperChain b.lines) (others r target))
  change q.cells=A at cells
  intro y hy
  have prior := route.pins r priorRank (family.rootAt addr) y (show y∈A from cells ▸ hy)
  obtain ⟨left,xs,right,_,hull,_,write⟩ := written
  have point : y.point∈chain (v.erase p big live).ret r := by
    unfold chain;rw [←q.hull.points];exact List.mem_map_of_mem hy
  have off : g y.point∉(xs.map Merger.Physical.Cell.point).map g := by
    intro hit
    obtain ⟨_,mem,same⟩ := List.mem_map.mp hit
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
    have inside : z.point∈chain (v.erase p big live).ret (Slot.target v p live) := by
      change z.point∈Solo.changed v p big live
      rw [after_chain,←hull.points]
      exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ hz))
    have eq := dir.distinct (member inside) (member point) same
    apply target
    exact unique (by rw [ranks];exact Slot.target_active v p live) hr (eq ▸ inside) point
  rw [write.outside _ off]
  exact prior

theorem restore_rank
    (route : Routed v p big live c d db ids m b w H mate fb g book frame s evidence)
    (ptr : s.reg 1=.ptr node)
    (fresh : node∉m.keys)
    (receipt : Cleanup.Arrival m d p H node (removedLines v p live) s t K)
    (others_ : Unmoved v p live d db m H K)
    (closed : Closed K) (q : Enqueued v p big live c d db K nextMate fb node g book mid next frame z k t u)
    (links : LinkedRoot K node) :
    Waiting (v.erase p big live).ret d db ids (handles (ports u)) m k K nextMate := by
  obtain ⟨x,param,ok⟩ := route.ready.ranks
  let y : Host 24 := ⟨Function.update x.reg 25 (u.reg 25),k ∪ ∅⟩
  have same : y.reg ∘ reg=x.reg ∘ reg := by funext i;fin_cases i <;> rfl
  have store_ : handles (ports u)=Function.update (handles (ports s)) 5 (u.reg 25) := by
    funext i
    fin_cases i
    · exact q.pins.level.trans (receipt.saved 5 (by decide))
    · exact q.pins.root.trans (receipt.saved 10 (by decide))
    · exact q.pins.lo.trans (receipt.saved 12 (by decide))
    · exact q.pins.hi.trans (receipt.saved 13 (by decide))
    · exact q.pins.release.trans (receipt.saved 14 (by decide))
    · rfl
  have handles_ : handles y=handles (ports u) := by
    rw [store_,←param];funext i;fin_cases i <;> rfl
  have start : Start y k ∅ K nextMate := by
    refine ⟨?_,rfl,(Finmap.disjoint_empty _).symm,q.ready.release,q.ready.packed_,fun _ => rfl⟩
    rw [same]
    exact ⟨closed,fun i => (ok.start.ready.2 i).grow receipt.keys⟩
  have state : Blocks.State v db ids (slotBank (window y K) m) m := by
    apply state_heap ok.state
    change (Store.base (R:=16) (K:=8) (⟨y.reg ∘ reg,K⟩ : Raw 24)).reg=_
    rw [same];rfl
  obtain ⟨root,eq⟩ := original_node route.path.entered ptr
  have hd := root.handle.trans (congrArg Word.ptr eq)
  obtain ⟨a,b,r,cnt,hull,_⟩ := receipt.output.stored
  have lines : ((v.erase p big live).ret.data.frame.epoch.head.blocks.get (Slot.target v p live)).lines=
      (removedLines v p live).erase p := by
    rw [erased_target]
    exact (BlockState.primary hs).erase_set _ _ (target_member v p live)
  refine ⟨y,handles_,start,state.erase p big live,receipt.rank ok.rank,?_,?_⟩
  · rw [(erase_order v p big live).1]
    intro i hi
    by_cases target : i=Slot.target v p live
    · subst i
      refine ⟨erased_present v p big live,⟨node,a++b++r,hd,cnt.chain,?_,cnt.count,links _ cnt.chain⟩⟩
      rw [lines]
      exact hull
    rw [(erase_order v p big live).2.2 i target]
    obtain ⟨k,Y,ptr,_,after_⟩ := others_ i hi target
    exact ⟨(ok.roots i hi).1,⟨after_.rootAt ptr⟩⟩
  · rw [(erase_order v p big live).1]
    intro i hi
    by_cases target : i=Slot.target v p live
    · subst i
      exact fun _ i id => (Word.ptr.inj (hd.symm.trans id)) ▸ fresh
    rw [(erase_order v p big live).2.2 i target]
    exact ok.empty i hi

theorem restore_layout
    (route : Routed v p big live c d db ids m b w H mate fb g book frame s evidence)
    (ptr : s.reg 1=.ptr node)
    (fresh : node∉m.keys)
    (receipt : Cleanup.Arrival m d p H node (removedLines v p live) s t K)
    (others_ : Unmoved v p live d db m H K)
    (kept : Kept H w mate K z nextMate) (closed : Closed K)
    (q : Enqueued v p big live c d db K nextMate fb node g book mid next frame z k t u)
    (links : LinkedRoot K node) :
    Lift.Layout c (v.erase p big live).ret d db ids u m k K nextMate (some fb) := by
  obtain ⟨h,fixed,cuts⟩ := route.ready.cuts
  have spare := kept.trans (outside_more q.kept K nextMate)
  refine ⟨restore_rank route ptr fresh receipt others_ closed q links,
    ⟨h,fixed.kept ⟨spare.spare⟩,cuts.change (q.top.trans (receipt.saved 35 (by decide)))
      (q.bot.trans (receipt.saved 36 (by decide)))⟩,?_⟩
  rw [erased_live]
  intro y hy
  exact (return_card receipt route.ready kept (Finset.mem_erase.mp hy).2).more q.kept

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
