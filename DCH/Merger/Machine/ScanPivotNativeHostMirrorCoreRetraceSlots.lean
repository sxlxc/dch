module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverQuery
import Mathlib.Tactic

/-! A finite band of scalar registers for deterministic replay. All registers outside the band, including the retained finger and geometric arguments, stay intact. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Retrace
open Shadow Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic ProtectedSearch Replay

abbrev Slot := Fin 35
abbrev Bank := Slot → ℝ

def port (i : Slot) : Reg := ⟨150+i.val,by change 150+i.val<192;omega⟩

def fill (s : Mem) (a : Bank) : Mem :=
  { s with reg := fun r => if h : 150≤r.val ∧ r.val<185 then
      .scalar (a ⟨r.val-150,by omega⟩) else s.reg r }

variable {s : Mem} {a b c : Bank} {i j k : Slot}

@[simp] theorem fill_reg (s : Mem) (a : Bank) (i : Slot) :
    (fill s a).reg (port i)=.scalar (a i) := by
  have ok : 150≤(port i).val ∧ (port i).val<185 := by dsimp only [port];omega
  simp only [fill,dite_eq_left ok]
  exact congrArg (fun j => Word.scalar (a j)) (Fin.ext (by simp [port]))

theorem fill_put (s : Mem) (a : Bank) (i : Slot) (x : ℝ) :
    (fill s a).put (port i) (.scalar x)=fill s (Function.update a i x) := by
  have inj : Function.Injective port := by
    intro k j e
    apply Fin.ext
    simpa [port] using congrArg Fin.val e
  suffices reg : ((fill s a).put (port i) (.scalar x)).reg=(fill s (Function.update a i x)).reg by
    exact congrArg (fun f => ({reg:=f,heap:=s.heap} : Mem)) reg
  funext r
  by_cases same : r=port i
  · subst r;simp [Store.put]
  rw [show ((fill s a).put (port i) (.scalar x)).reg r=(fill s a).reg r from
    Function.update_of_ne same ..]
  dsimp only [fill]
  split
  next limits =>
    have diff : (⟨r.val-150,by omega⟩ : Slot)≠i := by
      intro eq
      apply same
      apply Fin.ext
      have := congrArg Fin.val eq
      dsimp only [port] at *
      omega
    rw [Function.update_of_ne diff]
  rfl

abbrev RealRun (P : Routine R F) (a b : Bank) (k : ℕ) :=
  ∀s : Mem,P.Runs (fill s a) (fill s b) k s.size

structure Line where
  prog : Routine R F
  cost : ℕ
  act : Bank → Bank
  runs : ∀a,RealRun prog a (act a) cost
  low : ℕ
  keep : ∀a (i : Slot),i.val<low → act a i=a i

def lit (i : Slot) (x : ℝ) : Line where
  prog := (set (port i) x : Code).code 5
  cost := 1
  act a := Function.update a i x
  runs a s := ((set (port i) x : Code).sound 5 (s:=fill s a) <| by
    rw [←fill_put];rfl).1
  low := i.val
  keep _ j h := Function.update_of_ne (fun e => h.ne (congrArg Fin.val e)) ..

def mv (i j : Slot) : Line where
  prog := (assign (.copy (port i) (port j)) : Code).code 5
  cost := 1
  act a := Function.update a j (a i)
  runs a s := ((assign (.copy (port i) (port j)) : Code).sound 5 (s:=fill s a) <| by
    rw [←fill_put];simp [assign,Script.exec,Atom.exec,Assignment.eval]).1
  low := j.val
  keep _ k h := Function.update_of_ne (fun e => h.ne (congrArg Fin.val e)) ..

def ar (op : Arithmetic) (i j k : Slot) : Line where
  prog := (assign (.arithmetic op (port i) (port j) (port k)) : Code).code 5
  cost := 1
  act a := Function.update a k (op.eval (a i) (a j))
  runs a s := ((assign (.arithmetic op (port i) (port j) (port k)) : Code).sound 5 (s:=fill s a) <| by
    rw [←fill_put];simp [assign,Script.exec,Atom.exec,Assignment.eval]).1
  low := k.val
  keep _ l h := Function.update_of_ne (fun e => h.ne (congrArg Fin.val e)) ..

def noop : Line := ⟨.skip R F,0,id,fun _ _ => Routine.skip_runs _,35,fun _ _ _ => rfl⟩

def chain (P Q : Line) : Line where
  prog := .seq 5 P.prog Q.prog
  cost := P.cost+1+Q.cost
  act a := Q.act (P.act a)
  runs a s := by simpa only [max_self] using Routine.seq_runs 5 (P.runs a s) (Q.runs (P.act a) s)
  low := min P.low Q.low
  keep a i h := (Q.keep (P.act a) i (lt_min_iff.mp h).2).trans (P.keep a i (lt_min_iff.mp h).1)

theorem lt_test (a : Bank) (s : Mem) (i j : Slot) :
    (Comparison.less (port i) (port j)).target (fill s a)=some (decide (a i<a j)) := by
  simp [Comparison.target]

def test (i j : Slot) (P Q : Line) : Line where
  prog := .branch (.less (port i) (port j)) P.prog Q.prog
  cost := max P.cost Q.cost+1
  act a := if a i<a j then P.act a else Q.act a
  runs a s := by
    have h : (if decide (a i<a j) then P.prog else Q.prog).Runs (fill s a)
        (fill s (if a i<a j then P.act a else Q.act a)) (max P.cost Q.cost) s.size := by
      by_cases lt : a i<a j
      · simp only [decide_eq_true lt,ite_true,ite_eq_left lt]
        exact (P.runs a s).mono (le_max_left _ _) le_rfl
      · simp only [decide_eq_false lt,Bool.false_eq_true,ite_false,ite_eq_right lt]
        exact (Q.runs a s).mono (le_max_right _ _) le_rfl
    have go := Routine.branch_runs (lt_test a s i j) h
    exact go.mono le_rfl (max_self _).le
  low := min P.low Q.low
  keep a l h := by
    split
    · exact P.keep a l (lt_min_iff.mp h).1
    exact Q.keep a l (lt_min_iff.mp h).2

end Retrace

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
