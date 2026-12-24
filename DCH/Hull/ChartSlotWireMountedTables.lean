module

public import DCH.Hull.ChartSlotWireMountedLevels
import Mathlib.Tactic

/-! Both retained source tables, public locators and downward handles remain usable over the caller's updated frame. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

open Descent (Protected)
open Merger.Physical (Cell)
variable {S T : Finset Point} {l r child leaf root dir : ℕ}
  {base node : ℕ} {rows : List ℕ}


open Merger.Physical.SharedHandle.Alignment (Item addresses locate)
open Merger.Physical.SharedHandle.Creation (Ready)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload)

namespace Mounted
variable (q : Mounted H K d S T A B l r child leaf root)

private theorem ready {I : Merger.Inputs} {a b : ℕ} {es : List Item} {regs : FingerTree.Code.Registers}
    (old : Merger.Physical.SharedHandle.Creation.Ready ⟨regs,q.after_⟩ I dir a b X Y es)
    (sub : ∀i∈[dir,a,b]++addresses X Y++es.map Item.addr,i∈q.issued.ownedRows) :
    Merger.Physical.SharedHandle.Creation.Ready ⟨regs,K⟩ I dir a b X Y es := by
  refine ready_read old (fun _ hi f _ _ _ => q.single _ (sub _ hi) f) ?_
  intro z hz
  exact q.coordinates (Merger.Physical.SharedHandle.Retained.payload_old old hz).2

theorem lower_ready :
    let cache := q.fork.lowerCache
    Merger.Physical.SharedHandle.Creation.Ready ⟨cache.retained.regs,K⟩ (JoinDelete.inputsAt false S T)
      q.fork.childDir cache.l cache.r cache.a cache.b cache.entries :=
  q.ready q.issued.lower_ready (fun _ hit => q.private_ (List.mem_append_left _ hit))

theorem upper_ready :
    let cache := q.fork.upperCache
    Merger.Physical.SharedHandle.Creation.Ready ⟨cache.retained.regs,K⟩ (JoinDelete.inputsAt false (S∪T) ∅)
      q.fork.topDir cache.l cache.r cache.a cache.b cache.entries :=
  q.ready q.issued.upper_ready (fun _ hit => q.private_ (List.mem_append_right _ hit))

private theorem handle_row {I : Merger.Inputs} {a b : ℕ} {es : List Item}
    {m : FingerTree.Code.Memory} {p : Point}
    (old : Merger.Physical.SharedHandle.Creation.Ready m I dir a b X Y es) (hit : p∈I.visible) :
    locate es p∈es.map Item.addr := by
  have src := upperVertices_subset _ (mem_upperChain.mp hit)
  have either : ∃s,p∈I.side s := by
    change p∈I.left.toFinset∪I.right.toFinset at src
    exact (Finset.mem_union.mp src).elim
      (fun h => ⟨false,List.mem_toFinset.mp h⟩) (fun h => ⟨true,List.mem_toFinset.mp h⟩)
  obtain ⟨s,hs⟩ := either
  obtain ⟨v,hv,pt⟩ := old.find hs
  obtain ⟨e,he,_,_,addr⟩ := old.members hv
  rw [←pt,addr];exact List.mem_map_of_mem he

private theorem current {node slot handle} {p : Point}
    (old : Published q.after_ p node slot handle dir)
    (head : node∈q.issued.ownedRows) (src : slot∈q.issued.ownedRows) (ref_ : handle∈q.issued.ownedRows) :
    Published K p node slot handle dir := by
  obtain ⟨b,ptr,xx,yy⟩ := old.name
  have coord := q.coords _ _ _ xx yy
  exact ⟨(q.single _ src 3).trans old.handleAt,(q.single _ head 0).trans old.directory,
    (q.single _ ref_ 8).trans old.parent,(q.single _ ref_ 2).trans old.marked,
    b,(q.single _ ref_ 0).trans ptr,coord⟩

theorem location_low (hy : y∈q.fork.lower) :
    Published K y.point child y.addr (locate q.fork.lowerCache.entries y.point) q.fork.childDir := by
  refine q.current (q.issued.location_low hy) (q.header (by simp)) (q.lower (List.mem_map_of_mem hy))
    (q.private_ (List.mem_append_left _ (List.mem_append_right _ (handle_row q.lower_ready ?_))))
  rw [JoinDelete.inputsAt_visible,←q.fork.lowerHull.points];exact List.mem_map_of_mem hy

theorem location_high (hy : y∈q.fork.upper) :
    Published K y.point root y.addr (locate q.fork.upperCache.entries y.point) q.fork.topDir := by
  refine q.current (q.issued.location_high hy) (q.header (by simp)) (q.upper (List.mem_map_of_mem hy))
    (q.private_ (List.mem_append_right _ (List.mem_append_right _ (handle_row q.upper_ready ?_))))
  rw [JoinDelete.inputsAt_visible,Finset.union_empty,←q.fork.upperHull.points];exact List.mem_map_of_mem hy

theorem matched {sources} (hy : y.addr∈q.issued.ownedRows)
    (tag : word K y.addr 3=some (.ptr i)) (loc : i∈q.issued.ownedRows)
    (old : Matched q.after_ sources y) : Matched K sources y := by
  obtain ⟨s,⟨h,w,link,read_,test⟩,x,hx,point,edge⟩ := old
  have eq := Word.ptr.inj (Option.some.inj (tag.symm.trans ((q.single _ hy 3).trans link)))
  subst h
  exact ⟨s,⟨i,w,tag,(q.single _ loc 3).trans read_,test⟩,
    x,hx,point,(q.single _ hy 5).trans edge⟩

theorem low (y) (hy : y∈q.fork.lower) :
    Matched K (pair A B) y ∧ word K y.addr 2=some (.ptr child) := by
  have live := q.lower (List.mem_map_of_mem hy)
  refine ⟨q.matched live (q.location_low hy).handleAt
    (q.private_ (List.mem_append_left _ (List.mem_append_right _ (handle_row q.lower_ready ?_))))
    (q.issued.low _ hy).1,(q.single _ live 2).trans (q.issued.low _ hy).2⟩
  rw [JoinDelete.inputsAt_visible,←q.fork.lowerHull.points];exact List.mem_map_of_mem hy

theorem high (y) (hy : y∈q.fork.upper) :
    Matched K (pair q.fork.lower []) y ∧ word K y.addr 2=some (.ptr root) := by
  have live := q.upper (List.mem_map_of_mem hy)
  refine ⟨q.matched live (q.location_high hy).handleAt
    (q.private_ (List.mem_append_right _ (List.mem_append_right _ (handle_row q.upper_ready ?_))))
    (q.issued.high _ hy).1,(q.single _ live 2).trans (q.issued.high _ hy).2⟩
  rw [JoinDelete.inputsAt_visible,Finset.union_empty,←q.fork.upperHull.points];exact List.mem_map_of_mem hy

end Mounted


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
