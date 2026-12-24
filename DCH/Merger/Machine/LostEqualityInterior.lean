module

public import DCH.Merger.Machine.LostEqualityCrossBatch

/-! Remove the last callback before taking equality guards. With
positive span this leaves exactly the open interval. The two exterior
face records remain in service for their unchanged neighbours. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Overlay GuardIndex CertificateEventDelta
open scoped Classical

variable {S T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
  {a b : SiteEnd S T G} {w : Sites table a b} {q : Point}

def interior (w : Sites table a b) :=
  w.records.dropLast.filterMap (fun z => crossingOf (ownerKey z))

theorem right_order (w : Sites table a b) :
    w.rightCrossings.Pairwise (fun x y => x.1<y.1) := by
  have h := w.crossing_order
  cases eq : crossingOf (ownerKey a) <;> simp [crossingPoints,eq] at h
  · exact h
  · exact h.2

theorem right_end (w : Sites table a b) (width : a.point.1<b.point.1) :
    w.records=w.records.dropLast++[b] := by
  induction w with
  | done => exact (lt_irrefl _ width).elim
  | @step a v b cell tail ih =>
    rcases tail.order.eq_or_lt with eq|lt
    · have id : v=b := SiteEnd.column_injective eq
      have empty : tail.records=[] := List.eq_nil_iff_forall_not_mem.mpr fun z m =>
        let h := tail.record_range z m
        (not_lt_of_ge (h.2.trans_eq eq.symm)) h.1
      simp [Sites.records,empty,id]
    · have nonempty : tail.records≠[] := by
        intro h
        have last := tail.last_record
        rw [h,List.mem_singleton] at last
        exact (ne_of_lt lt) (congrArg (fun z : SiteEnd S T G => z.point.1) last.symm)
      change _::tail.records=(_::tail.records).dropLast++_
      rw [List.dropLast_cons_of_ne_nil nonempty,List.cons_append]
      exact congrArg (List.cons _) (ih lt)

theorem interior_append (w : Sites table a b) (width : a.point.1<b.point.1) :
    w.rightCrossings=interior w++(crossingOf (ownerKey b)).toList := by
  unfold Sites.rightCrossings
  rw [right_end w width,List.filterMap_append]
  cases h : crossingOf (ownerKey b) <;> simp [interior,h]

theorem interior_nodup (w : Sites table a b) (width : a.point.1<b.point.1) :
    (interior w).Nodup := by
  have order := right_order w
  rw [interior_append w width] at order
  change (interior w).Pairwise (·≠·)
  refine (List.pairwise_append.mp order).1.imp ?_
  rintro x y h rfl
  exact lt_irrefl _ h

theorem interior_le (w : Sites table a b) : (interior w).length≤w.records.length := by
  exact (List.length_filterMap_le ..).trans (by simp)

theorem interior_right (m : q∈interior w) : q∈w.rightCrossings := by
  obtain ⟨v,mv,eq⟩ := List.mem_filterMap.mp m
  exact List.mem_filterMap.mpr ⟨v,List.mem_of_mem_dropLast mv,eq⟩

theorem right_range (m : q∈w.rightCrossings) : a.point.1<q.1 ∧ q.1≤b.point.1 := by
  obtain ⟨z,mz,eq⟩ := List.mem_filterMap.mp m
  cases z with
  | selected => simp [ownerKey,crossingOf] at eq
  | equality g =>
    obtain rfl : g.point=q := by simpa [ownerKey,crossingOf] using eq
    exact w.record_range _ mz

theorem interior_range (m : q∈interior w) : a.point.1<q.1 ∧ q.1<b.point.1 := by
  have span := right_range (interior_right m)
  have width := span.1.trans_le span.2
  refine ⟨span.1,lt_of_le_of_ne span.2 ?_⟩
  intro eq
  have last : q∈(crossingOf (ownerKey b)).toList := by
    obtain ⟨z,_,key⟩ := List.mem_filterMap.mp m
    have col : z.point.1=q.1 := by
      cases z with
      | selected => simp [ownerKey,crossingOf] at key
      | equality g =>
        obtain rfl : g.point=q := by simpa [ownerKey,crossingOf] using key
        rfl
    rw [←SiteEnd.column_injective (col.trans eq),key]
    exact List.mem_singleton_self _
  have order := right_order w
  rw [interior_append w width] at order
  exact lt_irrefl _ ((List.pairwise_append.mp order).2.2 q m q last)

theorem interior_of_lt (m : q∈w.rightCrossings) (lt : q.1<b.point.1) : q∈interior w := by
  rw [interior_append w ((right_range m).1.trans lt)] at m
  rcases List.mem_append.mp m with mem|last
  · exact mem
  cases b with
  | selected => simp [ownerKey,crossingOf] at last
  | equality g =>
    obtain rfl : q=g.point := by simpa [ownerKey,crossingOf] using last
    exact (lt_irrefl _ lt).elim

theorem Marks.lookup {h P pub ks xs} (rows : Marks h P pub ks xs) {key} (m : key∈ks) :
    ∃v∈xs,Mark h P pub key v := by
  induction rows with
  | nil => cases m
  | cons row _ ih =>
    rcases List.mem_cons.mp m with rfl|tail
    · exact ⟨_,List.mem_cons_self,row⟩
    obtain ⟨v,mv,ok⟩ := ih tail
    exact ⟨v,.tail _ mv,ok⟩

theorem Marks.crossing {h P pub xs} (rows : Marks h P pub (w.records.map ownerKey) xs)
    (col : ∀p,(pub p).column=p.1) (m : q∈w.rightCrossings) :
    (pub q).addr∉P ∧ CertificateDifference.Column h ((pub q).addr,q.1) ∧ RefAt h (pub q).addr := by
  obtain ⟨z,mz,id⟩ := List.mem_filterMap.mp m
  obtain ⟨_,_,mark⟩ := rows.lookup (List.mem_map_of_mem (f:=ownerKey) mz)
  obtain ⟨safe,stored⟩ := mark.crossing q id
  rw [col] at stored
  exact ⟨safe,stored,mark.next q id⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
