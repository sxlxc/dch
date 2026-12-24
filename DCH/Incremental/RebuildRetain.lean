module

public import DCH.Incremental.RebuildDiscard
import Mathlib.Tactic

/-! The surviving input is linked to the accumulated list and inserted
into the new searchable chart. Its storage is reused in place. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.ResidentBase
open PointerMachine
open InputRows (Cell Mem Code)
open scoped Classical

theorem retain_result {s : Mem} {a xs done_ c p} (st : ScanAt s (a::xs) done_ c p)
    (current : a.point≠p) (nx : s.reg 32=InputRows.front xs) (x : s.reg 1=.scalar a.point.1) (y : s.reg 2=.scalar a.point.2) :
    ∃ t d k,ChoiceResult s t a xs done_ c d p k := by
  let b := linked s a done_
  obtain ⟨list,miss,missPt⟩ := Input_tail st.pendingList
  obtain ⟨outside_,apart⟩ := split_apart st.apart
  obtain ⟨newPt,fresh⟩ := split_fresh st.fresh
  have away : a.addr∉InputRows.names done_ ∧ a.addr∉c.rows.toFinset := by simpa [footprint,not_or] using outside_
  have keep (i) (ne : i≠a.addr) : b.heap.lookup i=s.heap.lookup i := Finmap.lookup_insert_of_ne _ ne
  have vb := st.base.chart.move (t:=b) (fun i hi => keep i (fun eq => away.2 (eq ▸ List.mem_toFinset.mpr hi))) rfl rfl rfl
  have pending := list.mono (fun i hi => keep i (fun eq => miss (eq ▸ hi)))
  have doneList := st.base.list.mono (fun i hi => keep i (fun eq => away.1 (eq ▸ hi)))
  have joined : InputRows.ListRep b.heap (a::done_) :=
    doneList.cons (Finmap.lookup_insert _) away.1 newPt
  have dis : Disjoint (InputRows.names (a::done_)) c.rows.toFinset := by
    rw [InputRows.names_cons,Finset.disjoint_insert_left];exact ⟨away.2,st.base.apart⟩
  have pendDis := Finset.disjoint_union_right.mp (show Disjoint (InputRows.names xs) (InputRows.names done_∪c.rows.toFinset) from apart)
  have pendChart (i) (hi : i∈InputRows.names xs) : i∈outside b c := Finset.mem_sdiff.mpr ⟨pending.cells.live hi,Finset.disjoint_left.mp pendDis.2 hi⟩
  have doneChart (i) (hi : i∈InputRows.names (a::done_)) : i∈outside b c := Finset.mem_sdiff.mpr ⟨joined.cells.live hi,Finset.disjoint_left.mp dis hi⟩
  obtain ⟨u,d,k,run,model,len,eq,frame,ports,time⟩ := insertChart_runs vb a.point newPt x y
  have off {i} (hi : i∈outside b c) : i∉d.rows.toFinset := (Finset.mem_sdiff.mp (show i∈outside u d from eq ▸ hi)).2
  have joined' := joined.mono (fun i hi => frame i (doneChart i hi))
  have pend' := pending.mono (fun i hi => frame i (pendChart i hi))
  have base : BaseAt u (a::done_) d :=
    ⟨joined',(ports 30 (by decide)).trans (by simp [b,linked,InputRows.front]),by simpa only [InputRows.points_cons] using model,
      Finset.disjoint_left.mpr (fun i hi => off (doneChart i hi))⟩
  have apart' : Disjoint (InputRows.names xs) (footprint (a::done_) d) := by
    rw [footprint,InputRows.names_cons,Finset.disjoint_union_right,Finset.disjoint_insert_right]
    exact ⟨⟨miss,pendDis.1⟩,Finset.disjoint_left.mpr (fun i hi => off (pendChart i hi))⟩
  have fresh' : Disjoint (InputRows.points xs) (InputRows.points (a::done_)) := by
    rw [InputRows.points_cons,Finset.disjoint_insert_right];exact ⟨missPt,fresh⟩
  have step := advanced_state base pend' apart' fresh' ((ports 32 (by decide)).trans nx)
    ((ports 33 (by decide)).trans st.x) ((ports 34 (by decide)).trans st.y) (by simp;have := st.bound;omega)
  have ev := link_exec (s:=s) st.cursor st.base.first st.pendingList.cells.1
  have ⟨attach,sz⟩ := relink.sound 29 ev
  have local_ := Routine.seq_runs 29 attach run
  have retained : retain.Runs s u (5+k) (s.size+6) := local_.mono le_rfl (by change b.size=s.size at sz;omega)
  have actual := choose_other x y st.x st.y current retained
  have out : output p a done_=a::done_ := by simp [output,current]
  refine ⟨u,d,5+k+2,⟨actual.mono le_rfl (by omega),by rwa [out],?_,?_⟩⟩
  · refine ⟨?_,?_⟩
    · intro i live unseen
      have free : i≠a.addr ∧ i∉InputRows.names xs ∧ i∉InputRows.names done_ ∧ i∉c.rows.toFinset := by
        simpa [occupied,footprint,not_or,and_assoc] using unseen
      have inside : i∈outside b c := Finset.mem_sdiff.mpr ⟨Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inr (Finmap.mem_keys.mp live))),free.2.2.2⟩
      refine ⟨(frame _ inside).trans (keep _ free.1),?_⟩
      simpa [out,occupied,footprint,not_or,and_assoc] using And.intro free.1 (And.intro free.2.1 (And.intro free.2.2.1 (off inside)))
    · have keys : b.heap.keys=s.heap.keys := by
        ext i;simp [b,linked,Finmap.mem_keys]
        intro eq;exact eq ▸ Finmap.mem_of_lookup_eq_some st.pendingList.cells.1
      have part := eq
      change u.heap.keys\d.rows.toFinset=b.heap.keys\c.rows.toFinset at part
      rw [keys] at part
      rw [out]
      ext i
      have local_ := Finset.ext_iff.mp part i
      simp only [Finset.mem_sdiff,occupied,footprint,Finset.mem_union,InputRows.names_cons,Finset.mem_insert] at *
      tauto
  · rw [out,InputRows.points_cons]
    have pos : 1≤logBudget (InputRows.points done_).card := Nat.le_add_right 1 _
    nlinarith only [time,pos]

end DCH.Incremental.ResidentBase
