module

public import DCH.Merger.Machine.ClippedScanPrune
public import DCH.Merger.Machine.BridgeGuards
public import DCH.Merger.Machine.BridgeStitch
import Mathlib.Tactic

/-! Walk the strict local hull from left to right. Optional old wing
heads stay resident. Their temporary copies bound the walk, including
when the new middle contains no vertex. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice
open scoped Classical

def wireProbe : Code := .branch (.equal 160 5) (set 166 0) <|
  .seq (load 160 6 162) <| .branch (.equal 148 5) (set 166 1) <|
    .branch (.equal 162 5) (set 166 0) (set 166 1)

structure Probed (s : Mem) (xs : List HullScan.Row) (guard_ : Option HullScan.Row) : Prop where
  current : s.reg 160=sampleHead (xs++guard_.toList)
  flag : s.reg 166=.scalar (if xs=[] then 0 else 1)
  next : ∀q qs,xs=q::qs → s.reg 162=sampleHead (qs++guard_.toList)

private theorem probe_null (s : Mem) (cur : s.reg 160=.nil) (nil_ : s.reg 5=.nil) :
    wireProbe.exec s=some (s.put 166 (.scalar 0)) := by
  simp [wireProbe,Script.exec,Comparison.target,cur,nil_,BridgeCode.set,assign,Atom.exec,Assignment.eval]

private theorem probe_row (s : Mem) {q : HullScan.Row} {tail : List HullScan.Row} {r : Option ℕ}
    (cur : s.reg 160=.ptr q.1) (hull : HullScan.HullRows s.heap (q::tail)) (right : s.reg 148=name r) (nil_ : s.reg 5=.nil) :
    let w := s.put 162 (sampleHead tail)
    wireProbe.exec s=some (w.put 166 (.scalar (if r.isSome && tail.isEmpty then 0 else 1))) := by
  have rd : (load 160 6 162 : Code).exec s=some (s.put 162 (sampleHead tail)) := read_exec cur hull.2.1
  have on_ : (Comparison.equal 160 5).target s=some false := by simp [Comparison.target,cur,nil_]
  simp only [wireProbe,Script.exec,on_,Bool.false_eq_true,↓reduceIte,rd,Option.bind_some]
  cases r <;> cases tail <;>
    simp [Script.exec,Comparison.target,Store.put,Function.update,right,nil_,sampleHead,name,BridgeCode.set,assign,Atom.exec,Assignment.eval]

theorem wire_probe (s : Mem) (xs : List HullScan.Row) (guard_ : Option HullScan.Row) (r : Option ℕ)
    (hull : HullScan.HullRows s.heap (xs++guard_.toList)) (cur : s.reg 160=sampleHead (xs++guard_.toList))
    (right : s.reg 148=name r) (sync : guard_.isSome=r.isSome) (nil_ : s.reg 5=.nil) :
    ∃t,wireProbe.exec s=some t ∧ t.heap=s.heap ∧ Probed t xs guard_ ∧
      ∀j : Reg,j≠162 → j≠166 → t.reg j=s.reg j := by
  cases xs with
  | nil =>
    cases guard_ with
    | none => exact ⟨_,probe_null s cur nil_,rfl,⟨cur,rfl,by simp⟩,fun _ _ ne => Function.update_of_ne ne ..⟩
    | some g =>
      obtain ⟨i,rfl⟩ := Option.isSome_iff_exists.mp (by simpa using sync.symm)
      exact ⟨_,probe_row (q:=g) (tail:=[]) s cur hull right nil_,rfl,⟨cur,rfl,by simp⟩,
        fun _ n m => (Function.update_of_ne m ..).trans (Function.update_of_ne n ..)⟩
  | cons q qs =>
    let tail := qs++guard_.toList
    have bit : (r.isSome && tail.isEmpty)=false := by
      cases r <;> cases guard_ <;> cases qs <;> simp_all [tail]
    obtain result := probe_row (q:=q) (tail:=tail) s cur hull right nil_
    rw [bit] at result
    exact ⟨_,result,rfl,⟨cur,by simp [Store.put,Function.update],by intro z zs h;cases h;rfl⟩,
      fun _ n m => (Function.update_of_ne m ..).trans (Function.update_of_ne n ..)⟩

def wireRow : Code := .seq (optionalWrite 164 6 160) <| .seq (putField 160 1 164) <|
  .seq (putField 160 2 160) <| .seq (assign (.copy 160 164)) (assign (.copy 162 160))

theorem wire_row (s : Mem) {p : ℕ} {l : Option ℕ} {n : Word} (ptr : s.reg 160=.ptr p) (next : s.reg 162=n)
    (left : s.reg 164=name l) (nil_ : s.reg 5=.nil) (alive : p∈s.heap.keys) (old : ∀i∈l,i∈s.heap.keys) :
    ∃t,wireRow.exec s=some t ∧ t.heap=applyEdits s.heap (rowEdits l p) ∧
      t.reg 160=n ∧ t.reg 164=.ptr p ∧ ∀j : Reg,j≠160 → j≠164 → t.reg j=s.reg j := by
  let a : Mem := {s with heap:=(Edit.mk l 6 (.ptr p)).apply s.heap}
  let b : Mem := {a with heap:=setField a.heap p 1 (name l)}
  let c : Mem := {b with heap:=setField b.heap p 2 (.ptr p)}
  have first : (optionalWrite 164 6 160).exec s=some a := by simpa only [a,ptr] using optional_exec (f:=6) (v:=160) left nil_ old
  have second : (putField 160 1 164 : Code).exec a=some b := by
    simpa only [b,show a.reg 164=name l from left] using putField_exec (s:=a) (v:=164) (f:=1) (show a.reg 160=.ptr p from ptr) (by simpa [a] using alive)
  have third : (putField 160 2 160 : Code).exec b=some c := by
    simpa only [c,show b.reg 160=.ptr p from ptr] using putField_exec (s:=b) (v:=160) (f:=2) (show b.reg 160=.ptr p from ptr) (by simpa [b,a,set_keys] using alive)
  let t := (c.put 164 (.ptr p)).put 160 n
  have move : (assign (.copy 160 164) : Code).exec c=some (c.put 164 (.ptr p)) := by
    change some (c.put 164 (s.reg 160))=_;rw [ptr]
  have advance : (assign (.copy 162 160) : Code).exec (c.put 164 (.ptr p))=some t := by
    change some ((c.put 164 (.ptr p)).put 160 (s.reg 162))=_;rw [next]
  exact ⟨t,by simp only [wireRow,Script.exec,first,second,third,move,advance,Option.bind_some],rfl,rfl,rfl,
    fun _ m n => (Function.update_of_ne m ..).trans (Function.update_of_ne n ..)⟩

end DCH.Merger.Physical.PaperReplace.ClippedLookup
