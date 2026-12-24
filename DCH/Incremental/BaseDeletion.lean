module

public import DCH.Incremental.RebuildScan
import Mathlib.Tactic

/-! Deletion in the native base heap. Destroy the old searchable chart
and rebuild from every surviving input, including previously hidden
points. Index and input rows can be interleaved with caller records. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.ResidentBase
open PointerMachine NeighborPayload
open InputRows (Cell Mem)
open scoped Classical

theorem prepare_runs {s : Mem} {xs c} (old : BaseAt s xs c) (p : Point)
    (x : s.reg 1=.scalar p.1) (y : s.reg 2=.scalar p.2) :
    ∃ v,prepare.Runs s v (4*c.rows.length+15) s.size ∧ ScanAt v xs [] emptyChart p ∧
      Frame s v (footprint xs c) (occupied xs [] emptyChart) := by
  let b := s.base (K:=7)
  obtain ⟨w,walk,heap,hd,zero,ports⟩ := Arena.Managed.sweep (s:=b) old.chart.index.managed old.chart.head old.chart.zero
  let m := w.extend (s.extra (K:=7))
  have lifted := (Arena.sweep 26 4).bank_runs (s.extra (K:=7)) walk
  rw [Store.extend_base] at lifted
  have low (i : Fin 30) : m.reg (Fin.castAdd 7 i)=w.reg i := by simp [m,Store.extend]
  have hx : m.reg 1=.scalar p.1 := (low 1).trans ((ports 1).trans x)
  have hy : m.reg 2=.scalar p.2 := (low 2).trans ((ports 2).trans y)
  have first : m.reg 30=InputRows.front xs := (bank_high (K:=7) s w 30 (by decide)).trans old.first
  have mh : m.reg 26=.nil := (low 26).trans hd
  have mz : m.reg 29=.nil := (low 29).trans zero
  have same (i) (miss : i∉c.rows.toFinset) : m.heap.lookup i=s.heap.lookup i := by
    change w.heap.lookup i=s.heap.lookup i
    rw [heap,Arena.clearedRows_lookup,ite_eq_right (fun hi => miss (List.mem_toFinset.mpr hi))];rfl
  have actual := Routine.seq_runs 29 lifted ((beginScan.sound 29 (begin_exec m mz)).1)
  have cap : m.size≤s.size := walk.output_size
  have base : BaseAt (started m) [] emptyChart :=
    ⟨InputRows.ListRep.nil _,rfl,empty_chart _ rfl mh mz,by simp⟩
  have inputs := old.list.mono (fun i hi => same i (Finset.disjoint_left.mp old.apart hi))
  refine ⟨started m,actual.mono (by change 4*c.rows.length+1+1+13≤_;omega) (max_le le_rfl cap),
    ⟨base,inputs,by simp [footprint,emptyChart],by simp,?_,?_,?_,?_,by simp [emptyChart]⟩,?_⟩
  · simpa [started,Store.put] using first
  · simp [started,Store.put,first]
  · simpa [started,Store.put] using hx
  · simpa [started,Store.put] using hy
  · refine ⟨?_,?_⟩
    · intro i _ free
      have flags : i∉InputRows.names xs ∧ i∉c.rows.toFinset := by simpa [footprint,not_or] using free
      exact ⟨same i flags.2,by simpa [occupied,footprint,emptyChart] using flags.1⟩
    · change w.heap.keys\occupied xs [] emptyChart=s.heap.keys\footprint xs c
      rw [heap,Arena.clearedRows_keys]
      ext i;simp [occupied,footprint,emptyChart,b,Store.base,not_or];tauto

def deleteRate := passRate+50

theorem delete_runs {s : Mem} {xs c} (old : BaseAt s xs c) (p : Point) (compact : c.rows.length≤6*xs.length)
    (x : s.reg 1=.scalar p.1) (y : s.reg 2=.scalar p.2) :
    ∃ t kept d k,rebuild.Runs s t k (s.size+6*xs.length) ∧ BaseAt t kept d ∧
      InputRows.points kept=(InputRows.points xs).erase p ∧
      Frame s t (footprint xs c) (footprint kept d) ∧ d.rows.length≤6*kept.length ∧
      k+d.credit (InputRows.points kept)≤deleteRate*(1+xs.length)*logBudget xs.length := by
  obtain ⟨v,start,st,frame⟩ := prepare_runs old p x y
  obtain ⟨t,kept,d,k,run,rep,points,keep,retained,time⟩ :=
    scan_runs v xs [] emptyChart p xs.length st (by simp)
  have all_ := Routine.seq_runs 29 start run
  have cap := start.output_size
  have budget : 1≤logBudget xs.length := Nat.le_add_right 1 _
  refine ⟨t,kept,d,_,all_.mono le_rfl (by omega),rep,by simpa using points,frame.trans keep,retained,?_⟩
  simp only [InputRows.points_nil,empty_credit,zero_add] at time
  unfold deleteRate
  nlinarith only [time,compact,budget,Nat.mul_le_mul_left (24*xs.length+17) budget,Nat.zero_le (passRate*logBudget xs.length)]

end DCH.Incremental.ResidentBase
