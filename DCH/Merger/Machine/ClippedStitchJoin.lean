module

public import DCH.Merger.Machine.ClippedStitchWire
import Mathlib.Tactic

/-! Retain each exterior address when sewing the two bounded hull
scans into the old clipped chain. Only middle rows and the old wing
heads occur in the field-write list. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice

def wireStart : Code := .seq (assign (.copy 147 164)) <|
  .branch (.equal 147 5) (assign (.copy 161 160)) (load 161 6 160)

private theorem wire_start (s : Mem) (l : Option ℕ) (clone : Option HullScan.Row) (tail : List HullScan.Row)
    (top : s.reg 161=sampleHead (clone.toList++tail)) (ptr : s.reg 147=name l)
    (sync : clone.isSome=l.isSome) (nil_ : s.reg 5=.nil) (hull : HullScan.HullRows s.heap (clone.toList++tail)) :
    wireStart.exec s=some ((s.put 164 (name l)).put 160 (sampleHead tail)) := by
  let a := s.put 164 (name l)
  have save : (assign (.copy 147 164) : Code).exec s=some a := by
    change some (s.put 164 (s.reg 147))=_;rw [ptr]
  cases l with
  | none =>
    cases clone with
    | some => contradiction
    | none =>
      have on_ : (Comparison.equal 147 5).target a=some true := by simp [Comparison.target,show a.reg 147=.nil from ptr,show a.reg 5=.nil from nil_]
      simp only [wireStart,Script.exec,save,Option.bind_some,on_,↓reduceIte]
      change some (a.put 160 (s.reg 161))=_
      rw [top];rfl
  | some i =>
    cases clone with
    | none => contradiction
    | some p =>
      have off : (Comparison.equal 147 5).target a=some false := by simp [Comparison.target,show a.reg 147=.ptr i from ptr,show a.reg 5=.nil from nil_]
      have rd : (load 161 6 160 : Code).exec a=some (a.put 160 (sampleHead tail)) := read_exec (show a.reg 161=.ptr p.1 from top) hull.2.1
      simp only [wireStart,Script.exec,save,Option.bind_some,off,Bool.false_eq_true,↓reduceIte,rd,a]

def wire : Routine R F := .seq 5 (wireStart.code 5) <| .seq 5 (wireProbe.code 5) <| .seq 5 wireLoop (wireFoot.code 5)
def joinWork (n : ℕ) := wireStart.cost+1+(wireProbe.cost+1+(wireCost n+1+wireFoot.cost))

theorem wire_chain (s : Mem) (xs : List HullScan.Row) (l r : Option ℕ) (lc rc : Option HullScan.Row)
    (left : s.reg 147=name l) (right : s.reg 148=name r)
    (ports : lc.isSome=l.isSome ∧ rc.isSome=r.isSome)
    (top : s.reg 161=sampleHead (lc.toList++xs++rc.toList)) (hull : HullScan.HullRows s.heap (lc.toList++xs++rc.toList))
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (lv : ∀i∈l,i∈s.heap.keys) (rv : ∀i∈r,i∈s.heap.keys)
    (nd : ((xs++rc.toList).map Prod.fst).Nodup) (apart : ∀q∈xs++rc.toList,q.1∉l) :
    ∃t,wire.Runs s t (joinWork xs.length) s.size ∧ t.heap=applyEdits s.heap (stitch l r (xs.map Prod.fst)) ∧
      t.reg 164=name ((xs.map Prod.fst).getLast?.or l) ∧ ∀j : Reg,j.val<160 → t.reg j=s.reg j := by
  let a := (s.put 164 (name l)).put 160 (sampleHead (xs++rc.toList))
  rw [List.append_assoc] at top hull
  have start : wireStart.exec s=some a := wire_start s l lc _ top left ports.1 nil_ hull
  have small (j : Reg) (lo : j.val<160) : a.reg j=s.reg j := by
    have off : j≠160 := fun eq => lo.ne (congrArg Fin.val eq)
    have high : j≠164 := fun eq => by subst j;contradiction
    exact (Function.update_of_ne off ..).trans (Function.update_of_ne high ..)
  have tail : HullScan.HullRows a.heap (xs++rc.toList) := by cases lc <;> first | exact hull | exact hull.2.2
  obtain ⟨b,probe,heap,active,keep⟩ := wire_probe a xs rc r tail rfl right ports.2 nil_
  have mid (j : Reg) (lo : j.val<160) : b.reg j=s.reg j :=
    (keep j (fun eq => by subst j;contradiction) (fun eq => by subst j;contradiction)).trans (small j lo)
  obtain ⟨u,t,walk,foot,result,tip,regs⟩ := wire_loop b xs l r rc (heap ▸ tail) active
    ((keep 164 (by decide) (by decide)).trans rfl) ((mid _ (by decide)).trans right) ports.2
    ((mid _ (by decide)).trans nil_) ((mid _ (by decide)).trans zero)
    (fun i h => heap ▸ lv i h) (fun i h => heap ▸ rv i h) nd apart
  have bsize : b.size=s.size := congrArg (fun h => h.keys.card) heap
  have usize := (wireFoot.sound 5 foot).2
  have tsize : t.size=b.size := by change t.heap.keys.card=b.heap.keys.card;rw [result,edits_keys]
  have exec := Routine.seq_runs 5 (wireStart.sound 5 start).1 (Routine.seq_runs 5 (wireProbe.sound 5 probe).1
    (Routine.seq_runs 5 walk (wireFoot.sound 5 foot).1))
  exact ⟨t,exec.mono le_rfl (by change max s.size (max s.size (max b.size u.size))≤_;omega),heap ▸ result,tip,fun j lo => (regs j lo).trans (mid j lo)⟩

end DCH.Merger.Physical.PaperReplace.ClippedLookup
