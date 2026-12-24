module

public import DCH.Incremental.RebuildRetain
import Mathlib.Tactic

/-! An entire native deletion pass. Each remaining input is consumed
once, and the amortized insertion credits telescope over its survivors. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.ResidentBase
open PointerMachine Merger.Physical.BridgeCode
open InputRows (Cell Mem Code)
open scoped Classical

theorem Frame.trans {s t u A B C} (first : Frame s t A B) (second : Frame t u B C) : Frame s u A C := by
  refine ⟨?_,second.keys.trans first.keys⟩
  intro i live miss
  obtain ⟨same,free⟩ := first.kept i live miss
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp live)
  obtain ⟨last,free'⟩ := second.kept i (Finmap.mem_of_lookup_eq_some (same.trans rd)) free
  exact ⟨last.trans same,free'⟩

theorem body_runs {s : Mem} {a xs done_ c p} (st : ScanAt s (a::xs) done_ c p) :
    ∃ t d k,body.Runs s t k (s.size+6) ∧ ScanAt t xs (output p a done_) d p ∧
      Frame s t (occupied (a::xs) done_ c) (occupied xs (output p a done_) d) ∧
      k+d.credit (InputRows.points (output p a done_))≤c.credit (InputRows.points done_)+
        (TrackedChain.rate+20)*logBudget (InputRows.points done_).card := by
  let b := loaded s a xs
  have load_ := (readCell.sound 29 (read_exec st.cursor st.pendingList.cells.1)).1
  have choice : ∃ t d k,ChoiceResult b t a xs done_ c d p k := by
    by_cases eq : a.point=p
    · exact discard_result st.loaded eq rfl rfl rfl
    · exact retain_result st.loaded eq rfl rfl rfl
  obtain ⟨u,d,k,result⟩ := choice
  have finish := (advance.sound 29 (advance_exec u result.next.base.chart.zero)).1
  have full := Routine.seq_runs 29 load_ (Routine.seq_runs 29 result.run finish)
  have size : u.size≤s.size+6 := result.run.output_size
  refine ⟨advanced u,d,12+k,full.mono (by change 6+1+(k+1+4)≤_;omega) (by change max s.size (max (s.size+6) u.size)≤_;omega),
    result.next,⟨result.frame.kept,result.frame.keys⟩,?_⟩
  have budget : 1≤logBudget (InputRows.points done_).card := Nat.le_add_right 1 _
  nlinarith only [result.charge,budget]

theorem after_points (p : Point) (a : Cell) (xs done_ : List Cell) :
    InputRows.points (output p a done_) ∪ (InputRows.points xs).erase p =
      InputRows.points done_ ∪ (InputRows.points (a::xs)).erase p := by
  ext q;by_cases eq : a.point=p <;> simp [output,eq,Finset.mem_erase];grind

theorem points_card {h xs} (list : InputRows.ListRep h xs) : (InputRows.points xs).card=xs.length := by
  simp [InputRows.points,List.toFinset_card_of_nodup list.distinct]

def passRate := TrackedChain.rate+22

theorem scan_runs (s : Mem) (xs done_ : List Cell) (c : Chart) (p : Point) (N : ℕ)
    (st : ScanAt s xs done_ c p) (total : xs.length+done_.length≤N) :
    ∃ t kept d k,scan.Runs s t k (s.size+6*xs.length) ∧ BaseAt t kept d ∧
      InputRows.points kept=InputRows.points done_∪(InputRows.points xs).erase p ∧
      Frame s t (occupied xs done_ c) (footprint kept d) ∧ d.rows.length≤6*kept.length ∧
      k+d.credit (InputRows.points kept)≤c.credit (InputRows.points done_)+passRate*logBudget N*xs.length+1 := by
  induction xs generalizing s done_ c with
  | nil =>
    have no : test.target s=some false := by simp [test,Comparison.target,st.flag,InputRows.front,marker,st.base.chart.zero]
    refine ⟨s,done_,c,1,(Routine.while_done no).mono le_rfl (by simp),st.base,by simp,?_,st.bound,by simp;omega⟩
    refine ⟨?_,by simp [occupied]⟩
    intro i _ miss
    exact ⟨rfl,by simpa [occupied] using miss⟩
  | cons a xs ih =>
    have yes : test.target s=some true := by simp [test,Comparison.target,st.flag,InputRows.front,marker,st.base.chart.zero]
    obtain ⟨t,d,k,first,next,frame,charge⟩ := body_runs st
    have sz : xs.length+(output p a done_).length≤N := by
      by_cases eq : a.point=p <;> simp [output,eq] <;> simp at total <;> omega
    obtain ⟨u,kept,f,j,tail,final_,points,rest,bound,time⟩ := ih t (output p a done_) d next sz
    have all_ := Routine.while_step yes first tail
    have space := first.output_size
    have hg : (InputRows.points done_).card≤N := by rw [points_card st.base.list];simp at total;omega
    have logged := Nat.mul_le_mul_left (TrackedChain.rate+20) (Rebuild.logBudget_mono hg)
    have positive : 1≤logBudget N := Nat.le_add_right 1 _
    refine ⟨u,kept,f,k+2+j,all_.mono le_rfl (by simp;omega),final_,points.trans (after_points ..),
      frame.trans rest,bound,?_⟩
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    unfold passRate at *
    nlinarith only [time,charge,logged,positive]

end DCH.Incremental.ResidentBase
