module

public import DCH.Incremental.RebuildChoice
import Mathlib.Tactic

/-! The matching input row is physically released. The accumulated chart,
all remaining inputs, and all caller-owned rows retain their contents. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.ResidentBase
open PointerMachine
open InputRows (Cell Mem Code)
open scoped Classical

structure ChoiceResult (s t : Mem) (a : Cell) (xs done_ : List Cell) (c d : Chart) (p : Point) (k : ℕ) : Prop where
  run : choose.Runs s t k (s.size+6)
  next : ScanAt (advanced t) xs (output p a done_) d p
  frame : Frame s t (occupied (a::xs) done_ c) (occupied xs (output p a done_) d)
  charge : k+d.credit (InputRows.points (output p a done_))≤c.credit (InputRows.points done_)+
    (TrackedChain.rate+8)*logBudget (InputRows.points done_).card

theorem discard_result {s : Mem} {a xs done_ c p} (st : ScanAt s (a::xs) done_ c p)
    (current : a.point=p) (nx : s.reg 32=InputRows.front xs) (x : s.reg 1=.scalar a.point.1) (y : s.reg 2=.scalar a.point.2) :
    ∃ t d k,ChoiceResult s t a xs done_ c d p k := by
  let t : Mem := ⟨s.reg,s.heap.erase a.addr⟩
  obtain ⟨list,miss,_⟩ := Input_tail st.pendingList
  obtain ⟨outside_,apart⟩ := split_apart st.apart
  obtain ⟨_,fresh⟩ := split_fresh st.fresh
  have keep (i) (ne : i≠a.addr) : t.heap.lookup i=s.heap.lookup i := Finmap.lookup_erase_ne ne
  have base : BaseAt t done_ c :=
    ⟨st.base.list.mono (fun i hi => keep i (fun eq => outside_ (Finset.mem_union_left _ (eq ▸ hi)))),st.base.first,
      st.base.chart.move (fun i hi => keep i (fun eq => outside_ (Finset.mem_union_right _ (eq ▸ List.mem_toFinset.mpr hi)))) rfl rfl rfl,st.base.apart⟩
  have pending := list.mono (fun i hi => keep i (fun eq => miss (eq ▸ hi)))
  have actual := Arena.freePtr_runs (R:=33) (F:=4) s 31 st.cursor (Finmap.mem_of_lookup_eq_some st.pendingList.cells.1)
  have run := choose_same ((x.trans (congrArg (Word.scalar ∘ Prod.fst) current)).trans st.x.symm)
    ((y.trans (congrArg (Word.scalar ∘ Prod.snd) current)).trans st.y.symm) actual
  have out : output p a done_=done_ := by simp [output,current]
  refine ⟨t,c,3,⟨run.mono le_rfl (by omega),by rw [out];exact advanced_state base pending apart fresh nx st.x st.y st.bound,?_,?_⟩⟩
  · refine ⟨?_,?_⟩
    · intro i _ unseen
      have off : i≠a.addr ∧ i∉occupied xs done_ c := by
        simpa [occupied,InputRows.names_cons,not_or,and_assoc] using unseen
      exact ⟨keep _ off.1,by rw [out];exact off.2⟩
    · rw [out];ext i
      simp only [t,Finmap.keys_erase,Finset.mem_sdiff,Finset.mem_erase,occupied,InputRows.names_cons,Finset.mem_union,Finset.mem_insert]
      tauto
  · rw [out]
    have pos : 1≤logBudget (InputRows.points done_).card := Nat.le_add_right 1 _
    nlinarith only [pos,Nat.zero_le (TrackedChain.rate*logBudget (InputRows.points done_).card)]

end DCH.Incremental.ResidentBase
