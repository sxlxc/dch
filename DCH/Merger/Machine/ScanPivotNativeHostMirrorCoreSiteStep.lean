module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreSiteFrames
import Mathlib.Tactic

/-! A site initialization step reads the next guard, computes its exact split and vertical interpolation, and pushes a fresh descriptor. All old records remain accessible on the next iteration. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

theorem site_step (s : Mem) {L loc i j stop p} (arr : ColumnArray L)
    (sorted : L.Pairwise fun p q => p.1<q.1) (th : Thread s.heap L loc)
    (prior : AtRank L loc arr.keys.first (s.reg 146) (s.reg 147))
    (at_ : s.reg 148=.ptr i) (end_ : s.reg 61=.ptr stop)
    (next : read s.heap i 2=some (.ptr j)) (col : Column s.heap j p)
    (valid : arr.Valid p.1) (span : InnerSpan L p.1) (empty : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃t work,siteStep.Runs s t work (s.size+1) ∧ t.size=s.size+1 ∧ Grows s.heap t.heap ∧
      t.reg 148=.ptr j ∧ t.reg 142=flagAt j stop ∧
      AtRank L loc (arr.right p.1).keys.first (t.reg 146) (t.reg 147) ∧
      AtRank L loc (arr.left p.1).keys.first (s.reg 146) (s.reg 147) ∧
      AtRank L loc (arr.left p.1).keys.past (t.reg 146) (t.reg 147) ∧
      (∃r : Descriptor t.heap (t.reg 149) (s.reg 149) (t.reg 146) (t.reg 147) (.ptr j) (arr.vertical p.1),
        r.id∉s.heap.keys) ∧
      (∀i : Reg,i.val<146 → i≠142 → t.reg i=s.reg i) ∧
      work+15*(arr.right p.1).keys.size≤15*arr.keys.size+222 := by
  obtain ⟨u,fee,scan,h,guard,⟨out⟩,pins,last,begin_,held,price⟩ :=
    split_site s arr sorted th prior at_ next col valid span empty zero
  obtain ⟨w,push,sz,grow,⟨row,unused⟩,keep⟩ := push_frame u out
  have wp := (keep 148 (by decide) (by decide)).trans guard
  have wq := (keep 61 (by decide) (by decide)).trans ((held _ (by decide) (by decide)).trans end_)
  let t := w.put 142 (flagAt j stop)
  have test : siteTest.exec w=some t := site_test w wp wq
  have all_ := Routine.seq_runs 5 scan (Routine.seq_runs 5 push (siteTest.sound 5 test).1)
  have us : u.size=s.size := congrArg (fun h : Storage => h.keys.card) h
  have left : t.reg 146=u.reg 146 := keep 146 (by decide) (by decide)
  have right : t.reg 147=u.reg 147 := keep 147 (by decide) (by decide)
  have prev := held 149 (by decide) (by decide)
  have cost : siteTest.cost≤3 := by decide
  refine ⟨t,_,all_.mono le_rfl (by omega),by change w.size=_;omega,h ▸ grow,wp,rfl,
    by rw [left,right];exact pins,by rw [begin_];exact prior,by rw [left,right,last];exact pins,?_,?_,by omega⟩
  · rw [left,right,←prev,←guard,←h]
    exact ⟨row,unused⟩
  intro i low ne
  have diff (j : Reg) (high : 146≤j.val) : i≠j := fun e => (low.trans_le high).ne (congrArg Fin.val e)
  exact (Function.update_of_ne ne ..).trans ((keep _ (diff 149 (by decide)) (diff 183 (by decide))).trans
    (held i (by omega) (by simp [diff 146 (by decide),diff 147 (by decide),diff 148 (by decide)])))

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
