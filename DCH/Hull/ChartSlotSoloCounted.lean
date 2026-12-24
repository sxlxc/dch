module

public import DCH.Hull.ChartSlotSoloAccounting
import Mathlib.Tactic

/-! Both horizontal chains and their counts survive the descent and the merger call. They are still in their original order just before the caller splices the packet. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

open Merger.Physical.SourceSplice (build_chain HasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
variable {node root : ℕ} {X : List Cell} {d : JoinDelete.Physical.Directory} {a : Descent.Machine}

theorem Frame.payload (post : Frame q H K) (old : q.Ready H)
    (src : HasPayload H x) : HasPayload K x := by
  obtain ⟨head,r,rd,xx,yy⟩ := src
  have off : x.base≠q.clear := by
    intro eq
    have hd := Wire.thread_head (q.cut old)
    have h : FingerTree.Code.read H x.base 1=some (.scalar x.point.2) :=
      Option.map_eq_some_iff.mpr ⟨_,rd,yy⟩
    rw [Wire.word] at hd
    rw [eq,hd] at h
    cases hx : q.erased <;> rw [hx] at h <;> cases h
  have found := Finmap.mem_of_lookup_eq_some rd
  obtain ⟨v,vrd⟩ := Finmap.mem_iff.mp (post.live found)
  refine ⟨(post.same _ (read_live head) 0 (.inr (by decide)) (.inr (by decide))).trans head,v,vrd,?_,?_⟩
  · simpa [FingerTree.Code.read,vrd,rd,xx] using post.same _ found 0 (.inr (by decide)) (.inr (by decide))
  · simpa [FingerTree.Code.read,vrd,rd,yy] using post.same _ found 1 (.inl off) (.inr (by decide))

structure Counted (H : Rows 9) (node : ℕ) (X : List Cell) : Prop where
  chain : Thread H node X
  count : FingerTree.Code.read H node 2=some (.scalar (X.length : ℕ))

theorem Counted.pass (src : Counted H node X) (post : Frame q H K) (old : q.Ready H)
    (apart : q.clear∉X.map Cell.addr) : Counted K node X := by
  have unequal : node≠q.clear := by
    intro eq
    have h := old.directory.parent q.right
    change FingerTree.Code.read H q.clear 2=some (.ptr q.dir) at h
    rw [←eq,src.count] at h; cases h
  have untouched : node∉q.es.map Item.addr := by
    intro hit
    obtain ⟨item,mem,eq⟩ := List.mem_map.mp hit
    have h := (old.refs item mem).2.2.2
    change FingerTree.Code.read H item.addr 2=some _ at h
    rw [eq,src.count,Merger.Physical.SharedHandle.Creation.markWord] at h
    split at h <;> cases h
  have same (i) (hi : i∈node::X.map Cell.addr) (f : Fin 9) (ne : f≠2) :
      FingerTree.Code.read K i f=FingerTree.Code.read H i f := by
    rcases List.mem_cons.mp hi with rfl|mem
    · exact post.same _ (read_live src.count) f (.inl unequal) (.inr ne)
    exact post.same _ (src.chain.cells.live _ mem) f (.inl (fun eq => apart (eq ▸ mem))) (.inr ne)
  have front := src.chain.forward.copy (fun i hi => same i hi _ (by decide))
  exact ⟨⟨front,src.chain.backward.copy (fun i hi => same i (by simpa using hi) _ (by decide)),
    src.chain.unique,build_chain _ front.2 (fun _ hc => post.payload old
      (Merger.Physical.SourceSplice.Chain.hasPayload src.chain.cells hc))⟩,
    (post.same _ (read_live src.count) _ (.inl unequal) (.inl untouched)).trans src.count⟩

theorem counted_after {dir l r : ℕ} (sent : Descent.Sent d p H K root i n a)
    (src : JoinDelete.Physical.JoinLevel.Root H node dir l r X) : Counted K node X := by
  have hd : FingerTree.Code.read H node 0=some (.ptr dir) :=
    Option.map_eq_some_iff.mpr ⟨_,src.data,rfl⟩
  refine ⟨thread_after sent src.level (.inl ⟨_,hd⟩),?_⟩
  obtain ⟨J,b,last,_,change,installed,out,_⟩ := sent.result
  have term := installed.bottom
  have stop := Descent.Vertical.bottom term
  have unequal : node≠b := by
    intro eq
    rw [eq,←change.same _ _ (by decide),stop.empty] at hd;cases hd
  rw [out.updated,Descent.unlink_read term.origin.1 stop]
  simp only [unequal,false_and,ite_false,and_false,show (2:Fin 9)≠6 from by decide]
  exact (change.same _ _ (by decide)).trans (Option.map_eq_some_iff.mpr ⟨_,src.data,rfl⟩)

namespace Join
open Wire (Mounted)
variable {d : JoinDelete.Physical.Directory} {S T : Finset Point} {A B : List Cell}
  {l r child leaf root : ℕ} {side : Bool} {a : Descent.Machine}
  {fork : Mounted H K d S T A B l r child leaf root}
  (issued : Wire.Issued fork x p side J a)
  (outside : p∉(if side then S else T))
variable {G : Rows 9} {t : Descent.Machine}

theorem Replaced.level (res : Replaced fork x p side outside J a G t) :
    Counted G child fork.fork.lower ∧ Counted G root fork.fork.upper := by
  obtain ⟨u,sent⟩ := res.issued.old
  let q := model res.issued outside
  have private_ : q.clear∈fork.fork.lowerCache.rows :=
    List.mem_append_left _ (List.mem_append_left _ q.clear_mem)
  have apart := fork.fork.cacheApart (List.mem_append_left _ private_)
  rw [List.map_append,List.mem_append] at apart
  exact ⟨(counted_after sent fork.lowerLevel).pass res.result.heap.toFrame
    (initial _ _) (fun h => apart (.inl h)),
    (counted_after sent fork.parent).pass res.result.heap.toFrame
    (initial _ _) (fun h => apart (.inr h))⟩

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
