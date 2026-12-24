module

public import DCH.Merger.ReestablishJoinedStore
import Mathlib.Tactic

/-! The joined candidate descriptor is computed from the already stored
left offset and the three block sizes. A comparison with the canonical
interval establishes its post-edit frame without conducting a rank query. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set OracleArray Overlay TreeSplitter
variable {S V T : Finset Point} {K : Finset Shortcut}

theorem CandidateFrame.first_vertex {p q : Point} {table : CandidateTable S} {s : Slice (SiteInput S)}
    (frame : CandidateFrame table p q s) (rows : SliceRows p q s) (width : p.1≤q.1) {j : ℕ} (pos : (UpperChain S)[j]?=some p) : s.first=j := by
  obtain ⟨hj,at_⟩ := List.getElem?_eq_some_iff.mp pos
  have first : s.first≤j := le_of_not_gt (fun lt => (lt_irrefl p.1) (at_ ▸ frame.earlier j hj lt))
  have past : j<s.past := lt_of_not_ge (fun ge => width.not_gt (at_ ▸ frame.later j hj ge))
  have here := frame.between rows s.first le_rfl (first.trans_lt past)
  obtain ⟨live,loc⟩ := here
  exact first.antisymm (le_of_not_gt (fun lt => loc.1.not_gt (at_ ▸ (upperChain_increasing S).rel_getElem_of_lt live hj lt)))

theorem SpliceView.Valid.common_position {v : SpliceView} (edit : v.Valid V T) {l z : Point} (left : v.leftEnd=some l)
    (old : z∈upperVertices V) (before : z.1≤l.1) : ∃ j : ℕ, (UpperChain V)[j]?=some z ∧ (UpperChain T)[j]?=some z := by
  let A := v.prefixPart++[l]
  let B := v.rightEnd.toList++v.suffixPart
  have oldList : UpperChain V=A++v.old::B := by rw [←edit.before.canonical]; simp [SpliceView.oldList,left,A,B,List.append_assoc]
  have newList : UpperChain T=A++(v.fresh++B) := by rw [←edit.after.canonical]; simp [SpliceView.newList,left,A,B,List.append_assoc]
  have mem := mem_upperChain.mpr old
  rw [oldList] at mem
  have has : z∈A := (List.mem_append.mp mem).resolve_right (fun h =>
    (List.pairwise_append.mp (oldList ▸ upperChain_increasing V)).2.2 l (by simp [A]) z h |>.not_ge before)
  obtain ⟨i,hi,at_⟩ := List.mem_iff_getElem.mp has
  have hit : A[i]?=some z := List.getElem?_eq_some_iff.mpr ⟨hi,at_⟩
  exact ⟨i,by rw [oldList,List.getElem?_append_left hi,hit],by rw [newList,List.getElem?_append_left hi,hit]⟩

def CandidateTable.joinSlice (table : CandidateTable T) (start count : ℕ) : Slice (SiteInput T) :=
  table.slice (min start table.data.size) (min (start+count) table.data.size) (by omega) (Nat.min_le_right ..)

theorem CandidateTable.joinSlice_spec {v : SpliceView} (edit : v.Valid V T) {l : Point} (left : v.leftEnd=some l)
    {p q e : Point} {old : CandidateTable V} (oldSlice : Slice (SiteInput V)) (oldRows : SliceRows p e oldSlice)
    (oldFrame : CandidateFrame old p e oldSlice) (pv : p∈upperVertices V) (anchor : p.1≤l.1) (oldWidth : p.1≤e.1) (width : p.1≤q.1)
    (rightSize : ℕ) (count : oldSlice.size+v.fresh.length+rightSize=(siteKeys T p q).length) (newTable : CandidateTable T) :
    let full := newTable.joinSlice oldSlice.first (oldSlice.size+v.fresh.length+rightSize)
    SliceRows p q full ∧ CandidateFrame newTable p q full := by
  let a := ColumnArray.build (UpperChain T) (upperChain_increasing T)
  let s := (newTable.interval a p q).handle
  have lo := ColumnArray.valid_build (upperChain_increasing T) p.1
  have hi := ColumnArray.valid_build (upperChain_increasing T) q.1
  have rows : SliceRows p q s := newTable.interval_correct a p q width lo hi
  have frame : CandidateFrame newTable p q s := CandidateFrame.start newTable a p q width lo hi
  obtain ⟨j,oldAt,newAt⟩ := edit.common_position left pv anchor
  have start := (oldFrame.first_vertex oldRows oldWidth oldAt).trans (frame.first_vertex rows width newAt).symm
  have size : s.size=oldSlice.size+v.fresh.length+rightSize := by
    rw [count,←closedPart_keys, List.length_map,←rows.points,List.length_map,Slice.length_items]
  have end_ := s.order
  have bound : s.past≤newTable.data.size := frame.backing ▸ s.bound
  have same : newTable.joinSlice oldSlice.first (oldSlice.size+v.fresh.length+rightSize)=s := by
    have ext_ {α : Type} (a b : Slice α) (h : a.data=b.data) (lo : a.first=b.first) (hi : a.past=b.past) : a=b := by
      cases a; cases b; simp_all
    apply ext_ (newTable.joinSlice oldSlice.first (oldSlice.size+v.fresh.length+rightSize)) s frame.backing.symm
    · change min oldSlice.first newTable.data.size=s.first; rw [start,Nat.min_eq_left (end_.trans bound)]
    · change min (oldSlice.first+_) newTable.data.size=s.past
      have sum : oldSlice.first+(oldSlice.size+v.fresh.length+rightSize)=s.past := by rw [start,←size]; unfold Slice.size; omega
      rw [sum,Nat.min_eq_left bound]
  exact same ▸ ⟨rows,frame⟩

end DCH.Merger
