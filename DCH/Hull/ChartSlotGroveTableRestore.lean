module

public import DCH.Hull.ChartSlotGroveTablePins
public import DCH.Hull.ChartSlotOwnerPinSoloWait
public import DCH.Hull.ChartSlotGroveIndexDisjoint
public import DCH.Hull.ChartSlotGroveIndexOthers
import Mathlib.Tactic

/-! Restore the preexisting rank table and the owner records after a promoted block changes. The only tree condition is the physical downward path for each returned occurrence. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open JoinDelete (inputsAt)
open SingletonEdit

namespace Solo

variable {fb : Fallback} {archive : Rows 6} {t : Desk} {big : 256≤j} {live : p∈v.data.live}
  {J K : Rows 9} {l r child leaf_ root : ℕ} {side : Bool}
  {S T : Finset Point} {A B : List Merger.Physical.Cell} {fork : Wire.Mounted J H d S T A B l r child leaf_ root}

variable {T₀ : Rows 9} {at_ : At v p live db m fork side}
  {z : Rows 6} {nextMate : ℕ → ℕ}
open Buckets.Packet (LineStack)


open Grove Upward
variable {node n work : ℕ} {x : Merger.Physical.Cell} {trees : List (Finset Point)}
  {u : Desk} {k b : Rows 6} {afterMate : ℕ → ℕ}

open Merger.Physical.SourceSplice (Thread)
variable {X : List Merger.Physical.Cell}

def LinkedRoot (K : Rows 9) (node : ℕ) :=
  ∀X,Thread K node X → Paths K node X


/-- Other slots retain the same ordered occurrence addresses, even if their
stored trees contain hidden points waiting for retirement. -/
def Unmoved (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live)
    (d : JoinDelete.Physical.Directory) (db : Slot.Table (epochHeight j)) (m : Rows 6)
    (H K : Rows 9) :=
  ∀r∈v.data.frame.epoch.head.ranks.flatten,r≠Slot.target v p live →
    ∃i A,(content m db r).block=.ptr i ∧
      Grove.At d H (v.data.frame.epoch.head.blocks.get r).lines i A ∧
      Grove.At d K (v.data.frame.epoch.head.blocks.get r).lines i A

theorem Unmoved.single (cover : Grove.Cover v d db m H)
    (receipt : Shipment hs m.keys d p H node x (removedLines v p live) n s t K trees work) :
    Unmoved v p live d db m H K := by
  intro i hi target
  obtain ⟨_,k,Y,ptr,prior⟩ := cover i hi
  have after_ := receipt.other_family prior (Grove.disjoint_target v p live i hi target)
  exact ⟨k,Y,ptr,prior.current,after_.current⟩

theorem Unmoved.marked {past : Grove.Archived rep j} {new_ : Block rep}
    {bill : Cleanup.Bill} {bills : List Cleanup.Bill}
    (cover : Grove.ArchivedForest v past d db m H)
    (receipt : Cleanup.Fulfilled hs m.keys d node p v.data.live s H X
      (past (Slot.target v p live)) t K new_ bill bills) :
    Unmoved v p live d db m H K := by
  intro i hi target
  obtain ⟨k,Y,ptr,prior,at_,_⟩ := cover.read hi
  have after_ := (receipt.other prior
    (cover.1.apart _ hi _ (Slot.target_active v p live) target)).current
  exact ⟨k,Y,ptr,at_,after_.thread,⟨after_.hull.chain,
    after_.hull.points.trans (cover.1.hull i hi).symm,after_.hull.handles⟩,
    after_.count,after_.vertical⟩

theorem restore_pins {evidence : Prop}
    (route : RoutedTree v p big live c d db ids m b w H mate fb g book frame s evidence)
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
    exact placed_positions route ptr receipt dir written (same ▸ q.thread)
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
      change z.point∈changed v p big live
      rw [after_chain,←hull.points]
      exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ hz))
    have eq := dir.distinct (member inside) (member point) same
    apply target
    exact unique (by rw [ranks];exact Slot.target_active v p live) hr (eq ▸ inside) point
  rw [write.outside _ off]
  exact prior

theorem restore_rank {evidence : Prop}
    (route : RoutedTree v p big live c d db ids m b w H mate fb g book frame s evidence)
    (ptr : s.reg 1=.ptr node)
    (fresh : node∉m.keys)
    (receipt : Cleanup.Arrival m d p H node (removedLines v p live) s t K)
    (others_ : Unmoved v p live d db m H K)
    (closed : Closed K) (q : Enqueued v p big live c d db K nextMate fb node g book next frame z k t u)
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

theorem restore_layout {evidence : Prop}
    (route : RoutedTree v p big live c d db ids m b w H mate fb g book frame s evidence)
    (ptr : s.reg 1=.ptr node)
    (fresh : node∉m.keys)
    (receipt : Cleanup.Arrival m d p H node (removedLines v p live) s t K)
    (others_ : Unmoved v p live d db m H K)
    (kept : Kept H w mate K z nextMate) (closed : Closed K)
    (q : Enqueued v p big live c d db K nextMate fb node g book next frame z k t u)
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

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
