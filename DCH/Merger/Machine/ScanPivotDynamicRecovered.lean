module

public import DCH.Merger.Machine.ScanPivotDynamicCorrections
import Mathlib.Tactic

/-! After either source splice, a measured two-row reconstruction suffices even on windows containing one of the modified neighbors. No pointer to the old heap will be used by a resumed query. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open OracleArray Overlay Historical
open scoped Classical


namespace Gaps
open CandidateWindow PointerMachine FingerTree.Code SourceSplice BridgeCode

private theorem count (l r : Option Point) (xs : List Cell) :
    (rows l r (xs.map Cell.point)).length=(xs.map Cell.addr).length := by
  simpa using congrArg List.length (rows_points l r (xs.map Cell.point))

theorem cached {V T : Finset Point} {old : CandidateTable V} {new_ : CandidateTable T}
    {m : Mem} {root : ℕ} {pre tail fresh : List Cell} {a z b : Cell}
    {src dst : ℕ → Option Row} {out : List Row} {before after_ : List Cell}
    (prior : before=pre++[a,z,b]++tail) (post : after_=pre++(a::fresh)++b::tail)
    (thread : Thread m.heap root after_) (left : m.reg 7=.ptr a.addr) (right : m.reg 8=.ptr b.addr)
    (preRows : old.data.toList.map view=rows none (some a.point) (pre.map Cell.point)++
      rows (pre.map Cell.point).getLast? (tail.map Cell.point).head? [a.point,z.point,b.point]++
      rows (some b.point) none (tail.map Cell.point))
    (postRows : new_.data.toList.map view=rows none (some a.point) (pre.map Cell.point)++out++
      rows (some b.point) none (tail.map Cell.point))
    (unique : (before.map Cell.addr).Nodup)
    (past : (before.map Cell.addr).map src=old.data.toList.map (some ∘ view))
    (present : (after_.map Cell.addr).map dst=new_.data.toList.map (some ∘ view)) :
    ∃c,(recover m z.point).ret=some c ∧ (recover m z.point).time=34 ∧
      ∀i∈before.map Cell.addr, (∀w,src i=some w → w.point≠z.point) → c.load dst i=src i := by
  subst before after_
  obtain ⟨rows_,bill⟩ := recovered thread left right z.point
  refine ⟨_,rows_,bill,?_⟩
  rw [←List.map_map (g:=some) (f:=view),preRows] at past
  rw [←List.map_map (g:=some) (f:=view),postRows] at present
  simp only [List.map_append (f:=Cell.addr),List.map_cons (f:=Cell.addr),
    List.map_nil (f:=Cell.addr)] at past present unique ⊢
  intro i hi
  exact delta_sound unique (count _ _ _) (count _ _ _) past present hi

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
