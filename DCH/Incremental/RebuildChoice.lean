module

public import DCH.Incremental.RebuildCursor
import Mathlib.Tactic

/-! The deletion pass tests both coordinates against the saved target.
Reading an input and advancing the cursor preserve the two index roots
and all input records. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.ResidentBase
open PointerMachine Merger.Physical.BridgeCode
open InputRows (Cell Mem Code)
open scoped Classical

theorem ScanAt.loaded {s xs done_ c p a} (st : ScanAt s (a::xs) done_ c p) :
    ScanAt (loaded s a xs) (a::xs) done_ c p :=
  ⟨⟨st.base.list,st.base.first,st.base.chart.move (fun _ _ => rfl) rfl rfl rfl,st.base.apart⟩,
    st.pendingList,st.apart,st.fresh,st.cursor,st.flag,st.x,st.y,st.bound⟩

theorem advanced_state {s : Mem} {xs done_ c p} (base : BaseAt s done_ c)
    (pending : InputRows.ListRep s.heap xs) (apart : Disjoint (InputRows.names xs) (footprint done_ c))
    (fresh : Disjoint (InputRows.points xs) (InputRows.points done_)) (cursor : s.reg 32=InputRows.front xs)
    (x : s.reg 33=.scalar p.1) (y : s.reg 34=.scalar p.2) (bound : c.rows.length≤6*done_.length) :
    ScanAt (advanced s) xs done_ c p :=
  ⟨⟨base.list,base.first,base.chart.move (fun _ _ => rfl) rfl rfl rfl,base.apart⟩,
    pending,apart,fresh,by simpa [advanced,Store.put] using cursor,
    by simp [advanced,Store.put,cursor],x,y,bound⟩

theorem choose_same {s t : Mem} {k cap} (x : s.reg 1=s.reg 33) (y : s.reg 2=s.reg 34) (ran : discard.Runs s t k cap) :
    choose.Runs s t (k+2) (max s.size cap) := by
  have left : (Comparison.equal 1 33).target s=some true := by simp [Comparison.target,x]
  have right : (Comparison.equal 2 34).target s=some true := by simp [Comparison.target,y]
  exact (Routine.branch_runs (P:=Routine.branch (.equal 2 34) discard retain) (Q:=retain) left (Routine.branch_runs (P:=discard) (Q:=retain) right ran)).mono le_rfl (by omega)

theorem choose_other {s t : Mem} {k cap} {a p : Point} (x : s.reg 1=.scalar a.1) (y : s.reg 2=.scalar a.2)
    (u : s.reg 33=.scalar p.1) (v : s.reg 34=.scalar p.2) (ne : a≠p) (ran : retain.Runs s t k cap) :
    choose.Runs s t (k+2) (max s.size cap) := by
  by_cases eq : a.1=p.1
  · have miss : a.2≠p.2 := fun h => ne (Prod.ext eq h)
    have left : (Comparison.equal 1 33).target s=some true := by simp [Comparison.target,x,u,eq]
    have right : (Comparison.equal 2 34).target s=some false := by simp [Comparison.target,y,v,miss]
    exact (Routine.branch_runs (P:=Routine.branch (.equal 2 34) discard retain) (Q:=retain) left (Routine.branch_runs (P:=discard) (Q:=retain) right ran)).mono le_rfl (by omega)
  · have left : (Comparison.equal 1 33).target s=some false := by simp [Comparison.target,x,u,eq]
    exact (Routine.branch_runs (P:=Routine.branch (.equal 2 34) discard retain) (Q:=retain) left ran).mono (by omega) le_rfl

structure Frame (s t : Mem) (old new_ : Finset ℕ) : Prop where
  kept : ∀i∈s.heap.keys,i∉old → t.heap.lookup i=s.heap.lookup i ∧ i∉new_
  keys : t.heap.keys\new_=s.heap.keys\old

def output (p : Point) (a : Cell) (done_ : List Cell) := if a.point=p then done_ else a::done_

theorem Input_tail {h a xs} (list : InputRows.ListRep h (a::xs)) :
    InputRows.ListRep h xs ∧ a.addr∉InputRows.names xs ∧ a.point∉InputRows.points xs := by
  have addr := List.nodup_cons.mp list.unique
  have pt := List.nodup_cons.mp list.distinct
  exact ⟨⟨list.cells.2,addr.2,pt.2⟩,fun h => addr.1 (List.mem_toFinset.mp h),fun h => pt.1 (List.mem_toFinset.mp h)⟩

theorem split_apart {a : Cell} {xs done_ c} (apart : Disjoint (InputRows.names (a::xs)) (footprint done_ c)) :
    a.addr∉footprint done_ c ∧ Disjoint (InputRows.names xs) (footprint done_ c) := by
  simpa only [InputRows.names_cons,Finset.disjoint_insert_left] using apart

theorem split_fresh {a : Cell} {xs done_} (apart : Disjoint (InputRows.points (a::xs)) (InputRows.points done_)) :
    a.point∉InputRows.points done_ ∧ Disjoint (InputRows.points xs) (InputRows.points done_) := by
  simpa only [InputRows.points_cons,Finset.disjoint_insert_left] using apart

end DCH.Incremental.ResidentBase
