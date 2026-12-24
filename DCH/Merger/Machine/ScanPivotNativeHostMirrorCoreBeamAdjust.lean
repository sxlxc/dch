module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamRank
import Mathlib.Tactic

/-! Select the first physical clipped edge from the supplied vertical finger. The sole correction tests a scaled equality and takes one predecessor link. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Beam
open HullScan Set

variable {r : Probe} {e : Edge} {p q z : Point} {a b : HPoint} {u v x y c : ℝ}
variable {s t w : Mem}
open Shadow EqualityIndex
variable {adj : Option Point} {right : Bool}
variable {X : Finset Point} {row : SiteInput X} {node i j : ℕ}
variable {L : List Point} {loc : Point→ℕ} {idx : ℕ} {cur : EdgeCursor L} {h : Storage}
variable {dir : Bool}
variable {lo hi : ℝ} {arr : AlignedArray L lo hi}

def remain : Code := assign (.copy 145 145)

def correct (dir : Bool) : Code :=
  if dir then
    .seq (getX 144 150) <| .seq (load 145 3 151) <| .seq (load 145 5 152) <|
    .seq (assign (.arithmetic .mul 150 152 150)) <|
    .branch (.equal 151 150) (load 145 1 145) remain
  else remain

theorem correct_exec {p q : Point} {out : Word}
    (input : Input s node) (pay : payloadAt s.heap node=some p)
    (ptr : s.reg 145=.ptr i) (value : Sample s.heap i q)
    (yes : dir=true ∧ q.1=p.1 → read s.heap i 1=some out)
    (no : ¬(dir=true ∧ q.1=p.1) → out=.ptr i) :
    ∃t,(correct dir).exec s=some t ∧ Frame s t ∧ t.reg 145=out := by
  cases dir with
  | false =>
    have eq := no (by simp)
    refine ⟨s.put 145 (s.reg 145),rfl,⟨rfl,?_⟩,ptr.trans eq.symm⟩
    intro j m
    rcases m with l|rfl|rfl|rfl|rfl
    · exact Function.update_of_ne (by intro eq;subst j;contradiction : j≠145) ..
    all_goals rfl
  | true =>
    obtain ⟨z,found⟩ := has_payload pay
    obtain ⟨a,scale,xv,_,dv⟩ := value
    let u := (s.put 150 (.ptr z)).put 150 (.scalar p.1)
    let v := u.put 151 (.scalar a.x)
    let w := v.put 152 (.scalar a.d)
    let b := w.put 150 (.scalar (p.1*a.d))
    have one : (getX 144 150 : Code).exec s=some u := getX_exec found input.source
    have two : (load 145 3 151 : Code).exec u=some v := read_exec (show u.reg 145=.ptr i from ptr) xv
    have three : (load 145 5 152 : Code).exec v=some w := read_exec (show v.reg 145=.ptr i from ptr) dv
    have four : (assign (.arithmetic .mul 150 152 150) : Code).exec w=some b := by
      simp [b,w,v,u,assign,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,Function.update]
    have test : (Comparison.equal 151 150).target b=some (decide (q.1=p.1)) := by
      simp [Comparison.target,b,w,v,Store.put,Function.update,scale.2.1,scale.1.ne']
    refine ⟨b.put 145 out,?_,⟨rfl,?_⟩,rfl⟩
    · simp only [correct,↓reduceIte,Script.exec,one,two,three,four,Option.bind_some,test]
      by_cases eq : q.1=p.1
      · simp only [eq,decide_true,↓reduceIte]
        exact read_exec (show b.reg 145=.ptr i from ptr) (yes ⟨rfl,eq⟩)
      simp only [eq,decide_false,Bool.false_eq_true,↓reduceIte]
      rw [no (by simp [eq]),←ptr]
      rfl
    intro j m
    rcases m with l|rfl|rfl|rfl|rfl
    · have ne (i : Reg) (hi : 143 ≤ i.val) : j≠i := fun e => (l.trans_le hi).ne (congrArg Fin.val e)
      simp [b,w,v,u,Store.put,ne 145 (by decide),ne 150 (by decide),ne 151 (by decide),ne 152 (by decide)]
    all_goals rfl

theorem correct_cost (dir : Bool) : (correct dir).cost≤12 := by cases dir <;> decide

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
