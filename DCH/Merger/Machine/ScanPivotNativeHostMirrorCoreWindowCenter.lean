module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWindowAnchor
import Mathlib.Tactic

/-! The executed search restores the exact mathematical cursor using one visit per crossed middle vertex plus the stopping row. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

open Reestablish

theorem pivot_cursor (s : Mem) {L loc x d a m b}
    (source : pivotInput s d x) (start : s.reg 147=wingEnd loc a)
    (sorted : L.Pairwise fun p q : Point => p.1<q.1) (th : Thread s.heap L loc)
    (c : Reestablish.Cursor L x) (span : InnerSpan L x) (repr : L=a.reverse++m++b)
    (left : ∀p∈a,p.1≤x) (right : ∀p∈b,x<p.1) (has : a≠[])
    (none_ : s.reg 5=.nil) (z : s.reg 19=.scalar 0) :
    ∃v,(pivotCursor d).Runs s v (15*m.length+30) s.size ∧ v.heap=s.heap ∧
      v.reg 147=wingEnd loc c.before ∧ v.reg 148=wingEnd loc c.after ∧
      ∀i : Reg,i.val<147 → v.reg i=s.reg i := by
  obtain ⟨i,ptr,access,links⟩ := after_left th repr has
  obtain ⟨u,initial,heap,x_,one,head,held⟩ := begin_cursor s source (start.trans ptr) access
  have cols (p) (hit : p∈m++b) : Column u.heap (loc p) p := by
    rw [heap]
    apply Sample.column
    apply th.rows
    rw [repr,List.append_assoc];exact List.mem_append_right _ hit
  obtain ⟨w,run,same,dest,keep⟩ := run_seek u true loc x (m++b) (heap ▸ links) cols head
    (a:=1) zero_lt_one (by rw [mul_one];exact x_) one
    ((held _ (by decide)).trans none_) ((held _ (by decide)).trans z)
  obtain ⟨eq,len⟩ := finger_slice c sorted repr left right
  change w.reg 174=wingEnd loc (upper x (m++b)).rest at dest
  rw [eq] at dest
  obtain ⟨j,ptr',back⟩ := after_right th c span
  obtain ⟨v,final_,hv,before_,after_,safe⟩ := end_cursor w (dest.trans ptr') (same ▸ heap ▸ back)
  have both := Routine.seq_runs 5 (beginCursor _ |>.sound 5 initial).1
    (Routine.seq_runs 5 run (endCursor.sound 5 final_).1)
  have us : u.size=s.size := congrArg (fun h : Storage => h.keys.card) heap
  have ws : w.size=u.size := congrArg (fun h : Storage => h.keys.card) same
  have cost : (beginCursor d).cost+endCursor.cost≤13 := by cases d <;> decide
  refine ⟨v,both.mono (by unfold upper at len;omega) (by omega),hv.trans (same.trans heap),before_,
    after_.trans dest,?_⟩
  intro i low
  have diff (j : Reg) (hi : 147≤j.val) : i≠j := fun e => (low.trans_le hi).ne (congrArg Fin.val e)
  have free : i∉wingRegs true := by
    simp [wingRegs,scanReg,diff 174 (by decide),diff 176 (by decide),diff 177 (by decide),diff 178 (by decide)]
  exact (safe _ low).trans ((keep i free).trans (held i (by omega)))

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
