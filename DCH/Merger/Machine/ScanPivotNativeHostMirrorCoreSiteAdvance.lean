module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreSiteCursor
import Mathlib.Tactic

/-! Advance monotonically to one more construction-site boundary. The number of PM comparisons is at most one plus the number of array keys handed to the new site. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

theorem Thread.advance {h L loc Q P x} (th : Thread h L loc)
    (arr : ColumnArray L) (shape : L=P++Q) (rank : P.length=arr.keys.first)
    (sorted : L.Pairwise fun p q => p.1<q.1) (hit : arr.Valid x) (span : InnerSpan L x) :
    let walk := upper x Q
    ∃a b,wingEnd loc walk.rest=.ptr b ∧ read h b 1=some (.ptr a) ∧
      Nonempty (Beside h a b x (arr.vertical x)) ∧
      AtRank L loc (arr.right x).keys.first (.ptr a) (.ptr b) ∧
      (arr.left x).keys.past=(arr.right x).keys.first ∧ (arr.left x).keys.first=arr.keys.first ∧
      walk.visits+(arr.right x).keys.size=arr.keys.size+1 := by
  let r := upper x Q
  have hitP := split_rank arr hit shape rank
  have order := sorted
  rw [shape] at order
  obtain ⟨chosen,end_⟩ := MarkerGap.readWhile_spec (accept true x) Q (List.pairwise_append.mp order).2.1
    (fun _ _ a b => decide_eq_true (a.le.trans (of_decide_eq_true b)))
  have bounds : L=P++r.taken++r.rest := by rw [List.append_assoc,show r.taken++r.rest=Q from readWhile_append ..,←shape]
  have low (p) (mem : p∈P++r.taken) : p.1≤x := by
    rcases List.mem_append.mp mem with m|m
    · exact hitP _ m
    change r.taken=_ at chosen
    rw [chosen] at m
    simpa [accept] using (List.mem_filter.mp m).2
  have high (p) (mem : p∈r.rest) : x<p.1 := by
    change r.rest=_ at end_
    rw [end_] at mem
    simpa [accept] using (List.mem_filter.mp mem).2
  obtain ⟨a,b,ap,bq,_,back,index,pair⟩ := th.cut arr bounds hit span low high
  have bill := charge_split arr x rank index
  have visits : r.visits=r.taken.length+1 := (MarkerGap.readWhile_cost ..).2
  refine ⟨loc a,loc b,by rw [wingEnd,List.head?_map,bq];rfl,back,pair,
    ⟨_,_,bounds,index.symm,by rw [ap];rfl,by rw [wingEnd,List.head?_map,bq];rfl⟩,rfl,?_,?_⟩
  · simp [ColumnArray.left,SplitArraySpec.split,SplitArraySpec.slice]
  rw [visits];omega

def nextColumn : Code := .seq (load 148 2 148) <| .seq (load 148 3 180) <|
  .seq (load 148 5 182) (assign (.copy 147 174))

theorem next_column (s : Mem) {i j p}
    (at_ : s.reg 148=.ptr i) (next : read s.heap i 2=some (.ptr j)) (col : Column s.heap j p) :
    ∃v,(nextColumn).exec s=some v ∧ v.heap=s.heap ∧ v.reg 148=.ptr j ∧ v.reg 174=s.reg 147 ∧
      (∃d : ℝ,0<d ∧ v.reg 180=.scalar (p.1*d) ∧ v.reg 182=.scalar d) ∧
      ∀i : Reg,i.val<173 → i≠148 → v.reg i=s.reg i := by
  obtain ⟨d,good,num,den⟩ := col
  let a := s.put 148 (.ptr j)
  let u := a.put 180 (.scalar (p.1*d))
  let w := u.put 182 (.scalar d)
  let v := w.put 174 (s.reg 147)
  have one : (load 148 2 148 : Code).exec s=some a := read_exec at_ next
  have two : (load 148 3 180 : Code).exec a=some u := read_exec (by simp [a,Store.put]) num
  have three : (load 148 5 182 : Code).exec u=some w := read_exec (show u.reg 148=.ptr j from rfl) den
  refine ⟨v,?_,rfl,rfl,rfl,⟨d,good,rfl,rfl⟩,?_⟩
  · simp only [nextColumn,Script.exec,one,two,three,Option.bind_some];rfl
  intro i low ne
  have diff (j : Reg) (hi : 173≤j.val) : i≠j := fun e => (low.trans_le hi).ne (congrArg Fin.val e)
  simp [v,w,u,a,Store.put,ne,diff 174 (by decide),diff 180 (by decide),diff 182 (by decide)]

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
