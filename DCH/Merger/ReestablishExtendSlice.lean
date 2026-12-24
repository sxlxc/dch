module

public import DCH.Merger.ReestablishJoinSlice
import Mathlib.Tactic

/-! An extended open cell uses the unchanged prefix or shifted suffix
position of its selected endpoint. Its other bound is obtained by counting
only the new packet columns before or after its new equality. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray TreeSplitter
open scoped Classical
variable {S V T : Finset Point} {K : Finset Shortcut}

theorem CandidateFrame.past_vertex {p q : Point} {table : CandidateTable S} {s : Slice (SiteInput S)}
    (frame : CandidateFrame table p q s) (rows : SliceRows p q s) (width : p.1≤q.1) {j : ℕ} (pos : (UpperChain S)[j]?=some q) : s.past=j+1 := by
  obtain ⟨hj,at_⟩ := List.getElem?_eq_some_iff.mp pos
  have first : s.first≤j := le_of_not_gt (fun lt => width.not_gt (at_ ▸ frame.earlier j hj lt))
  have past : j<s.past := lt_of_not_ge (fun ge => (lt_irrefl q.1) (at_ ▸ frame.later j hj ge))
  apply le_antisymm _ past
  apply le_of_not_gt
  intro longer
  obtain ⟨live,loc⟩ := frame.between rows (j+1) (by omega) longer
  exact loc.2.not_gt (at_ ▸ (upperChain_increasing S).rel_getElem_of_lt hj live (by omega))

theorem SpliceView.Valid.suffix_position {v : SpliceView} (edit : v.Valid V T) {r z : Point} (right : v.rightEnd=some r)
    (old : z∈upperVertices V) (after : r.1≤z.1) : ∃ j k : ℕ, (UpperChain V)[j]?=some z ∧ (UpperChain T)[k]?=some z ∧ k+1=j+v.fresh.length := by
  let A := v.prefixPart++v.leftEnd.toList
  let B := r::v.suffixPart
  have oldList : UpperChain V=(A++[v.old])++B := by rw [←edit.before.canonical]; simp [SpliceView.oldList,right,A,B,List.append_assoc]
  have newList : UpperChain T=(A++v.fresh)++B := by rw [←edit.after.canonical]; simp [SpliceView.newList,right,A,B,List.append_assoc]
  have mem := mem_upperChain.mpr old
  rw [oldList] at mem
  have has : z∈B := (List.mem_append.mp mem).resolve_left (fun h =>
    (List.pairwise_append.mp (oldList ▸ upperChain_increasing V)).2.2 z h r (by simp [B]) |>.not_ge after)
  obtain ⟨i,hi,at_⟩ := List.mem_iff_getElem.mp has
  have hit : B[i]?=some z := List.getElem?_eq_some_iff.mpr ⟨hi,at_⟩
  refine ⟨(A++[v.old]).length+i,(A++v.fresh).length+i,?_,?_,by simp only [List.length_append,List.length_cons,List.length_nil]; omega⟩
  · rw [oldList,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,hit]
  · rw [newList,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,hit]

theorem CandidateTable.slice_at {tab : CandidateTable S} {p q : Point} {s : Slice (SiteInput S)}
    (frame : CandidateFrame tab p q s) (start len : ℕ) (first : start=s.first) (size : len=s.size) :
    tab.joinSlice start len=s := by
  have ext_ (a b : Slice (SiteInput S)) (data : a.data=b.data) (lo : a.first=b.first) (hi : a.past=b.past) : a=b := by cases a; cases b; simp_all
  have ord := s.order
  have end_ : s.past≤tab.data.size := frame.backing ▸ s.bound
  apply ext_ _ _ frame.backing.symm
  · change min start tab.data.size=s.first; rw [first,Nat.min_eq_left (ord.trans end_)]
  · change min (start+len) tab.data.size=s.past
    have eq : start+len=s.past := by rw [first,size]; unfold Slice.size; omega
    rw [eq,Nat.min_eq_left end_]

/-- Both formulas refer to the old record and to the newly supplied points. -/
def SpliceView.extensionSlice (v : SpliceView) (right : Bool) (tab : CandidateTable T) (start past : ℕ) (x : ℝ) : Slice (SiteInput T) :=
  let add := if right then v.fresh.countP (fun z => decide (x≤z.1)) else v.fresh.countP (fun z => decide (z.1≤x))
  let size := past-start+add
  tab.joinSlice (if right then past+v.fresh.length-1-size else start) size

theorem CandidateTable.extend_left_frame {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    {prior : CandidateTable V} {p e q : Point} {s : Slice (SiteInput V)} (old : CandidateFrame prior p e s) (rows : SliceRows p e s)
    (pv : p∈upperVertices V) (before : p.1≤l.1) (edge : e.1∈Ioo l.1 v.old.1) (cross : q.1∈Ioo l.1 r.1) (w : p.1≤e.1)
    {tab : CandidateTable T} {full : Slice (SiteInput T)} (f : CandidateFrame tab p q full) (rr : SliceRows p q full) :
    v.extensionSlice false tab s.first s.past q.1=full := by
  obtain ⟨i,oi,ni⟩ := edit.common_position left pv before
  have first := old.first_vertex rows w oi
  have next := f.first_vertex rr (before.trans cross.1.le) ni
  have parts := congrArg List.length (edit.extend_left left right before edge cross)
  have priorSize := congrArg List.length rows.points
  have newSize := congrArg List.length rr.points
  simp only [List.length_map,Slice.length_items] at priorSize newSize
  unfold SpliceView.extensionSlice
  apply CandidateTable.slice_at f _ _ (first.trans next.symm)
  simp only [Bool.false_eq_true,↓reduceIte,List.countP_eq_length_filter, List.length_append] at parts ⊢
  change s.size+_=full.size
  omega

theorem CandidateTable.extend_right_frame {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    {prior : CandidateTable V} {p e q : Point} {s : Slice (SiteInput V)} (old : CandidateFrame prior e q s) (rows : SliceRows e q s)
    (qv : q∈upperVertices V) (after : r.1≤q.1) (edge : e.1∈Ioo v.old.1 r.1) (cross : p.1∈Ioo l.1 r.1) (w : e.1≤q.1)
    {tab : CandidateTable T} {full : Slice (SiteInput T)} (f : CandidateFrame tab p q full) (rr : SliceRows p q full) :
    v.extensionSlice true tab s.first s.past p.1=full := by
  obtain ⟨i,j,oi,nj,shift⟩ := edit.suffix_position right qv after
  have past := old.past_vertex rows w oi
  have next := f.past_vertex rr (cross.2.le.trans after) nj
  have parts := congrArg List.length (edit.extend_right left right after edge cross)
  have priorSize := congrArg List.length rows.points
  have newSize := congrArg List.length rr.points
  simp only [List.length_map,Slice.length_items] at priorSize newSize
  simp only [List.length_append] at parts
  have size : s.size+v.fresh.countP (fun z => decide (p.1≤z.1))=full.size := by rw [List.countP_eq_length_filter]; omega
  unfold SpliceView.extensionSlice
  apply CandidateTable.slice_at f _ _ _ size
  simp only [↓reduceIte]
  have end_ := full.order
  change s.past+v.fresh.length-1-(s.size+_)=full.first
  rw [size]
  unfold Slice.size
  omega

end DCH.Merger
