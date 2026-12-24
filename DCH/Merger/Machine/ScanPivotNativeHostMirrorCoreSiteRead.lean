module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreSiteAdvance
import Mathlib.Tactic

/-! One initial site split on the PM. The moving finger advances from the preceding station and the polynomial projection uses the very edge found by that walk. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

def setNext : Code := .seq (load 174 1 146) (assign (.copy 174 147))
def splitSite : Routine R F := .seq 5 (nextColumn.code 5) <| .seq 5 (seek true) <|
  .seq 5 (setNext.code 5) ((projectAt 146 147 148).code 5)

theorem split_site (s : Mem) {L loc i j p}
    (arr : ColumnArray L) (sorted : L.Pairwise fun p q => p.1<q.1)
    (th : Thread s.heap L loc) (prior : AtRank L loc arr.keys.first (s.reg 146) (s.reg 147))
    (at_ : s.reg 148=.ptr i) (next : read s.heap i 2=some (.ptr j)) (col : Column s.heap j p)
    (valid : arr.Valid p.1) (span : InnerSpan L p.1) (empty : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃t work,splitSite.Runs s t work s.size ∧ t.heap=s.heap ∧ t.reg 148=.ptr j ∧
      Nonempty (Output t (arr.vertical p.1) 159 160 161) ∧
      AtRank L loc (arr.right p.1).keys.first (t.reg 146) (t.reg 147) ∧
      (arr.left p.1).keys.past=(arr.right p.1).keys.first ∧ (arr.left p.1).keys.first=arr.keys.first ∧
      (∀i : Reg,i.val<150 → i∉[146,147,148] → t.reg i=s.reg i) ∧
      work+15*(arr.right p.1).keys.size≤15*arr.keys.size+200 := by
  obtain ⟨P,Q,shape,rank,_,cursor⟩ := prior
  obtain ⟨u,open_,hu,pu,first,⟨d,pos,x,y⟩,ku⟩ := next_column s at_ next col
  have tail : Links u.heap 6 (Q.map loc) .nil := by
    have full := th.paths.forward
    rw [shape,List.map_append,links_append] at full
    exact hu ▸ full.2
  have cols (q) (m : q∈Q) : Column u.heap (loc q) q := hu ▸ (th.rows q (shape ▸ List.mem_append_right _ m)).column
  obtain ⟨w,walk,hw,stop,kw⟩ := run_seek u true loc p.1 Q tail cols (first.trans cursor)
    pos x y ((ku _ (by decide) (by decide)).trans empty) ((ku _ (by decide) (by decide)).trans zero)
  obtain ⟨a,b,head,prev,⟨edge⟩,pins,last,begin_,count⟩ := th.advance arr shape rank sorted valid span
  have end_ : w.reg 174=.ptr b := stop.trans head
  have heap := hw.trans hu
  have kept (i : Reg) (lo : i.val<150) : w.reg i=u.reg i := by
    have diff (k : Reg) (high : 150≤k.val) : i≠k := fun e => (lo.trans_le high).ne (congrArg Fin.val e)
    exact kw _ (by simp [wingRegs,scanReg,diff 174 (by decide),diff 176 (by decide),diff 177 (by decide),diff 178 (by decide)])
  let z := (w.put 146 (.ptr a)).put 147 (.ptr b)
  have moved : setNext.exec w=some z := by
    have rd : (load 174 1 146 : Code).exec w=some (w.put 146 (.ptr a)) := read_exec end_ (heap ▸ prev)
    simp only [setNext,Script.exec,rd,Option.bind_some]
    change some ((w.put 146 (.ptr a)).put 147 (w.reg 174))=_
    rw [end_]
  have current : z.reg 148=.ptr j := (kept _ (by decide)).trans pu
  obtain ⟨t,project,hp,result,keep⟩ := project_at z 146 147 148 rfl rfl current (heap ▸ edge) (heap ▸ col)
    (by decide) (by decide) (by decide)
  have both := Routine.seq_runs 5 (nextColumn.sound 5 open_).1 (Routine.seq_runs 5 walk
    (Routine.seq_runs 5 (setNext.sound 5 moved).1 ((projectAt 146 147 148).sound 5 project).1))
  have sz₁ : u.size=s.size := congrArg (fun h : Storage => h.keys.card) hu
  have sz₂ : w.size=s.size := congrArg (fun h : Storage => h.keys.card) heap
  have sz₃ : z.size=s.size := sz₂
  refine ⟨t,_,both.mono le_rfl (by omega),hp.trans heap,(keep _ (by decide)).trans current,result,
    by rw [keep _ (by decide),keep _ (by decide)];exact pins,last,begin_,?_,?_⟩
  · intro i low m
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at m
    exact (keep _ low).trans ((Function.update_of_ne m.2.1 ..).trans ((Function.update_of_ne m.1 ..).trans
      ((kept _ low).trans (ku _ (by omega) m.2.2))))
  have price : nextColumn.cost+setNext.cost+(projectAt 146 147 148).cost≤180 := by decide
  unfold upper at count
  omega

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
