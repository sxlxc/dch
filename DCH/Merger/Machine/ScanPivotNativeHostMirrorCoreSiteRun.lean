module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreSiteLoop
import Mathlib.Tactic

/-! Initialize all construction sites with one station walk. The caller supplies only first and last station pointers and the actual first aligned edge. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

theorem site_run (s : Mem) {L loc i stop xs} (arr : ColumnArray L)
    (sorted : L.Pairwise fun p q => p.1<q.1) (th : Thread s.heap L loc)
    (prior : AtRank L loc arr.keys.first (s.reg 146) (s.reg 147))
    (at_ : s.reg 60=.ptr i) (end_ : s.reg 61=.ptr stop)
    (line : Line s.heap i stop xs) (order : (columns xs).Pairwise (·≤·))
    (valid : ∀x∈columns xs,arr.Valid x ∧ InnerSpan L x)
    (empty : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃t,siteRun.Runs s t (feeAt arr xs+8) (s.size+xs.length) ∧ t.size=s.size+xs.length ∧ Grows s.heap t.heap ∧
      Frames t.heap loc s.heap.keys (s.reg 146) (s.reg 147) .nil xs
        (arr.splitSites (columns xs)).cuts (t.reg 149) ∧
      t.reg 148=.ptr stop ∧ ∀i : Reg,i.val<146 → i≠142 → t.reg i=s.reg i := by
  let a := s.put 148 (.ptr i)
  let b := a.put 149 .nil
  let u := b.put 142 (flagAt i stop)
  have one : (assign (.copy 60 148) : Code).exec s=some a := by change some (s.put 148 (s.reg 60))=_;rw [at_]
  have two : (assign (.clear 149) : Code).exec a=some b := rfl
  have three : siteTest.exec b=some u := site_test b (show b.reg 148=.ptr i from rfl) end_
  have init : siteStart.exec s=some u := by simp only [siteStart,Script.exec,one,two,three,Option.bind_some]
  obtain ⟨t,finish,sz,g,frames,done_,keep⟩ := site_loop u arr sorted th prior rfl end_ line order valid
    empty zero rfl s.heap.keys (Finset.Subset.refl _)
  have both := Routine.seq_runs 5 (siteStart.sound 5 init).1 finish
  have op : siteStart.cost≤7 := by decide
  have start : u.size=s.size := rfl
  refine ⟨t,both.mono (by omega) (by omega),sz,g,frames,done_,?_⟩
  intro i low ne
  have diff (j : Reg) (hi : 146≤j.val) : i≠j := fun e => (low.trans_le hi).ne (congrArg Fin.val e)
  exact (keep _ low ne).trans (by simp [u,b,a,Store.put,ne,diff 148 (by decide),diff 149 (by decide)])

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
