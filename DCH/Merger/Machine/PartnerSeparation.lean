module

public import DCH.Merger.Machine.OldPartners
import Mathlib.Tactic

/-! The public packet allocator separates all new shells from the old
handles and both source threads. Distinct fresh coordinates therefore
have disjoint registration writes, including hidden coincidences. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Creation
open PointerMachine FingerTree.Code SourceSplice Alignment Register
open scoped Classical

theorem Ready.opposite_location {m I dir l r A B es} (s : Ready m I dir l r A B es) {d : Bool} {q o}
    (hit : oldAt I es (cells (!d) A B) q=some o) :
    o.cell.addr∈addresses A B ∧ ∃ e∈es, e.addr=o.handle ∧ e.group.primary.point=q.point := by
  obtain ⟨mem,eq,ha,_⟩ := oldAt_some hit
  obtain ⟨e,he,_,ep,at_⟩ := s.members mem
  have included : o.cell∈A++B := by
    cases d <;> first | exact List.mem_append_left _ mem | exact List.mem_append_right _ mem
  refine ⟨List.mem_map_of_mem included,e,he,?_,ep.symm.trans eq⟩
  rw [eq,←ha] at at_
  exact at_.symm

theorem Ready.separate_packet {m I dir l r A B es} (s : Ready m I dir l r A B es) (d : Bool) (xs : List Cell)
    (shells : (xs.map Cell.addr).Nodup) (points : (xs.map Cell.point).Nodup)
    (new_ : ∀ a∈xs.map Cell.addr, a∉m.heap.keys) : Separate (oldAt I es (cells (!d) A B)) xs := by
  let src := oldAt I es (cells (!d) A B)
  have oldShell (a : ℕ) (h : a∈addresses A B) : a∈m.heap.keys := by
    rw [addresses,List.map_append] at h
    exact (List.mem_append.mp h).elim (s.roots.leftSource.cells.live _) (s.roots.rightSource.cells.live _)
  have oldHandle {e : Item} (he : e∈es) : e.addr∈m.heap.keys := by
    obtain ⟨_,lk,_⟩ := fetch (s.refs e he).2.2.1
    exact Finmap.mem_of_lookup_eq_some lk
  have apart (p q : Cell) (hp : p∈xs) (hq : q∈xs) (different : p≠q) :
      (reads p (src p)).Disjoint (writes q (src q)) := by
    have newP := new_ _ (List.mem_map_of_mem (f:=Cell.addr) hp)
    have newQ := new_ _ (List.mem_map_of_mem (f:=Cell.addr) hq)
    have fresh : p.addr≠q.addr := fun id => different (List.inj_on_of_nodup_map shells hp hq id)
    have coord : p.point≠q.point := fun id => different (List.inj_on_of_nodup_map points hp hq id)
    cases left : src p with
    | none =>
      cases right : src q with
      | none => simpa [reads,writes] using fresh.symm
      | some y =>
        obtain ⟨_,e,he,ha,_⟩ := s.opposite_location right
        have hd : p.addr≠y.handle := fun eq => newP (eq ▸ ha ▸ oldHandle he)
        simp [reads,writes,fresh,hd]
    | some x =>
      obtain ⟨shX,e,he,ha,ep⟩ := s.opposite_location left
      have hx : x.handle∈m.heap.keys := ha ▸ oldHandle he
      have no1 : x.handle≠q.addr := fun eq => newQ (eq ▸ hx)
      have no2 : x.cell.addr≠q.addr := fun eq => newQ (eq ▸ oldShell _ shX)
      cases right : src q with
      | none => simp [reads,writes]; exact ⟨fresh.symm,no1.symm,no2.symm⟩
      | some y =>
        obtain ⟨_,f,hf,hb,fp⟩ := s.opposite_location right
        have no3 : p.addr≠y.handle := fun eq => newP (eq ▸ hb ▸ oldHandle hf)
        have no4 : x.handle≠y.handle := by
          intro eq
          have same := List.inj_on_of_nodup_map s.handles he hf (ha.trans (eq.trans hb.symm))
          exact coord (ep.symm.trans (same ▸ fp))
        have no5 : x.cell.addr≠y.handle := by
          intro eq
          exact s.separate (List.mem_map_of_mem (f:=Item.addr) hf) (hb.trans eq.symm ▸ shX)
        simp [reads,writes]; exact ⟨⟨fresh.symm,no1.symm,no2.symm⟩,no3.symm,no4.symm,no5.symm⟩
  have nd : xs.Nodup := shells.of_map _
  exact nd.imp_of_mem (fun {p q} hp hq ne => ⟨apart p q hp hq ne,apart q p hq hp ne.symm⟩)

end DCH.Merger.Physical.SharedHandle.Creation
