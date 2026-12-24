module

public import DCH.Hull.ChartSlotSoloItems
import Mathlib.Tactic

/-! A physical replacement changes the endpoints of the departing source and the visibility flags of handles. The surviving source thread and all coordinate rows remain available. -/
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

open Merger.Physical.SharedHandle (Valid Directory)
open Merger.Physical.SharedHandle.Retained (read_live payload_old)
open Merger.Physical.SourceSplice (HasPayload build_chain)

structure Frame (q : Model) (H K : Rows 9) : Prop where
  live : H.keys⊆K.keys
  same : ∀i∈H.keys,∀f : Fin 9,(i≠q.clear ∨ f≠1 ∧ f≠8) →
    (i∉q.es.map Item.addr ∨ f≠2) → FingerTree.Code.read K i f=FingerTree.Code.read H i f

structure Edited (q : Model) (H K : Rows 9) : Prop extends Frame q H K where
  front : FingerTree.Code.read K q.clear 1=some .nil
  back : FingerTree.Code.read K q.clear 8=some .nil
  marked : ∀p∈q.after_,FingerTree.Code.read K (q.loc p) 2=some (.ptr (q.loc p))

namespace Model

theorem clear_mem (q : Model) : q.clear∈[q.dir,q.l,q.r] := by
  cases eq : q.right <;> simp [clear,headers,eq]

theorem shell (old : q.Ready H) (hx : x∈q.A++q.B) :
    x.addr≠q.clear ∧ x.addr∉q.es.map Item.addr ∧ x.base≠q.clear :=
  ⟨fun eq => old.reserved q.clear_mem
    (List.mem_append_left _ (eq ▸ List.mem_map_of_mem hx)),
    fun hit => old.separate hit (List.mem_map_of_mem hx),
    fun eq => old.reserved q.clear_mem (List.mem_append_right _ (eq ▸ List.mem_map_of_mem hx))⟩

theorem other_headers (old : q.Ready H) (d : Bool) :
    headers q.l q.r d∉q.es.map Item.addr := by
  intro hit
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hit
  cases d
  · exact (old.privateHeaders _ hv).1 eq
  · exact (old.privateHeaders _ hv).2.1 eq

theorem directory (old : q.Ready H) (fr : Frame q H K) : Merger.Physical.SharedHandle.Directory K q.dir (headers q.l q.r) := by
  constructor
  · intro d
    have h := old.directory.header d
    exact (fr.same _ (read_live h) _ (.inr (by cases d <;> decide)) (.inr (by cases d <;> decide))).trans h
  · intro d
    have h := old.directory.parent d
    exact (fr.same _ (read_live h) _ (.inr (by decide)) (.inl (other_headers old d))).trans h

theorem payload (old : q.Ready H) (fr : Frame q H K) (hx : x∈q.A++q.B) : HasPayload K x := by
  obtain ⟨sh,v,lk,xx,yy⟩ := payload_old old hx
  have at_ := Finmap.mem_of_lookup_eq_some lk
  have rd₀ := fr.same _ at_ 0 (.inr (by decide)) (.inr (by decide))
  have rd₁ := fr.same _ at_ 1 (.inl (shell old hx).2.2) (.inr (by decide))
  obtain ⟨r,hit⟩ := Finmap.mem_iff.mp (fr.live at_)
  exact ⟨(fr.same _ (read_live sh) 0 (.inr (by decide)) (.inr (by decide))).trans sh,
    r,hit,by simpa [FingerTree.Code.read,lk,hit,xx] using rd₀,
    by simpa [FingerTree.Code.read,lk,hit,yy] using rd₁⟩

theorem retained (old : q.Ready H) (fr : Frame q H K) : Thread K q.keep q.siblings := by
  have start := q.thread old
  have same (i) (hi : i∈q.keep::q.siblings.map Cell.addr) (f : Fin 9) (ne : f≠2) :
      FingerTree.Code.read K i f=FingerTree.Code.read H i f := by
    rcases List.mem_cons.mp hi with rfl|src
    · exact fr.same _ (read_live start.forward.1) f (.inl (q.different old)) (.inr ne)
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp src
      have both := q.sub.subset hc
      exact fr.same _ (read_live (payload_old old both).1) f (.inl (shell old both).1) (.inr ne)
  have front := start.forward.copy (fun i hi => same i hi _ (by decide))
  exact ⟨front,start.backward.copy (fun i hi => same i (by simpa using hi) _ (by decide)),
    start.unique,build_chain _ front.2 (fun _ hc => payload old fr (q.sub.subset hc))⟩

end Model

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
