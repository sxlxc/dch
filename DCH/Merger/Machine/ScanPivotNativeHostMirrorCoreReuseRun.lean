module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreReuseLoop
import Mathlib.Tactic

/-! The left boundary gets the same height test as every interior station. The result is kept in register 156 and the forward descriptor head in register 150. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

def enterLoop : Code := .seq (assign (.clear 150)) reuseTest
def frontTest : Code := .seq (assign (.copy 60 151)) <| .seq (assign (.copy 144 154)) <|
  .seq (assign (.copy 145 155)) judge

def classify : Routine R F := .seq 5 (enterLoop.code 5) (.seq 5 reclassify (frontTest.code 5))

theorem classify_run (s : Mem) {loc L base a b xs ys z p x}
    (frames : Frames s.heap loc (L:=L) base a b .nil xs ys (s.reg 149))
    (left : s.reg 60=.ptr z) (first : Sample s.heap z p) (projection : Output s x 143 144 145)
    (none_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (heights : ∀z∈xs,Sample s.heap z.1 z.2) :
    ∃t,classify.Runs s t (32*xs.length+32) s.size ∧ Preserved s.heap t.heap base ∧
      Directed t.heap loc base a b .nil xs ys (t.reg 150) ∧ t.reg 156=status p x ∧
      ∀i : Reg,i.val<149 → t.reg i=s.reg i := by
  let u := s.put 150 .nil
  let v := u.put 157 (reuseBit (u.reg 149))
  have init : enterLoop.exec s=some v := by
    have e : (assign (.clear 150) : Code).exec s=some u := rfl
    simp only [enterLoop,Script.exec,e,Option.bind_some,reuse_test u none_,v]
  obtain ⟨w,part,old,out,_,bit,kept⟩ := frames.reverse v rfl rfl rfl none_ zero rfl heights
  have keep (i : Reg) (low : i.val<149) : w.reg i=s.reg i := by
    have diff (l : Reg) (hi : 149≤l.val) : i≠l := fun e => (low.trans_le hi).ne (congrArg Fin.val e)
    exact (kept _ low).trans (by simp [v,u,Store.put,diff 150 (by decide),diff 157 (by decide)])
  have off : (Comparison.less 19 157).target w=some false := by
    norm_num [Comparison.target,bit,reuseBit,(keep 19 (by decide)).trans zero]
  have loop_ := part _ _ _ (Routine.while_done off)
  let y := ((w.put 151 (w.reg 60)).put 154 (w.reg 144)).put 155 (w.reg 145)
  obtain ⟨t,exec,heap,tag,regs⟩ := judge_exec y (old.sample first) projection.correct
    ((keep 60 (by decide)).trans left) ((keep _ (by decide)).trans projection.y)
    ((keep _ (by decide)).trans projection.scale)
  have test : frontTest.exec w=some t := exec
  have run := Routine.seq_runs 5 (enterLoop.sound 5 init).1 (Routine.seq_runs 5 loop_ (frontTest.sound 5 test).1)
  have ws : w.size=s.size := congrArg Finset.card old.keys
  have vs : v.size=s.size := rfl
  have end_ : t.heap=w.heap := heap
  have cap : enterLoop.cost+frontTest.cost≤29 := by decide
  refine ⟨t,run.mono (by omega) (by omega),end_ ▸ old,?_,tag,?_⟩
  · rw [end_,regs 150 (by decide)]
    exact out
  intro i low
  have diff (l : Reg) (hi : 149≤l.val) : i≠l := fun e => (low.trans_le hi).ne (congrArg Fin.val e)
  exact (regs _ (by omega)).trans (by simp [y,Store.put,diff 151 (by decide),diff 154 (by decide),diff 155 (by decide),keep _ low])

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
