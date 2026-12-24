module
public import DCH.Unified.Merger.DisjointCore.ShadowProgram
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Shadow
open PointerMachine DCH.Merger.Physical.BridgeCode PerturbCmp
open scoped Classical

variable {s : State} {high wall : Bool} {v n a b q r : TaggedPoint}

def column (high : Bool) (v a b q : TaggedPoint) : Option TaggedPoint → Bool
  | none => accepts high (decidePred polyCmpX ![q,v])
  | some r => accepts high (decidePred polyMeetXVsPt ![a,b,q,r,v])

def side (high : Bool) (v n a b q : TaggedPoint) : Option TaggedPoint → Bool
  | none => accepts true (decidePred polyRayShadow ![v,n,a,b,q])
  | some r => accepts false (decidePred polySideOfMeet
    (if high then ![n,v,a,b,q,r] else ![v,n,a,b,q,r]))

def Holds (s : State) (i : Slot) : Option TaggedPoint → Prop
  | none => s.reg (arg i) = .nil
  | some p => Has s i p

theorem column_exec {r : Option TaggedPoint}
    (hv : Has s 0 v) (ha : Has s 2 a) (hb : Has s 3 b)
    (hq : Has s 4 q) (hr : Holds s 5 r) :
    Returns (columnTest high r.isNone) s (column high v a b q r) := by
  cases r with
  | none =>
    apply check_exec polyCmpX (ports:=![4,0]) (ps:=![q,v])
    intro i;fin_cases i
    · exact hq
    exact hv
  | some r =>
    apply check_exec polyMeetXVsPt (ports:=![2,3,4,5,0]) (ps:=![a,b,q,r,v])
    intro i;fin_cases i <;> first | exact ha | exact hb | exact hq | exact hr | exact hv

theorem side_exec {r : Option TaggedPoint}
    (hv : Has s 0 v) (hn : Has s 1 n) (ha : Has s 2 a) (hb : Has s 3 b)
    (hq : Has s 4 q) (hr : Holds s 5 r) :
    Returns (sideTest high r.isNone) s (side high v n a b q r) := by
  cases r with
  | none =>
    apply check_exec polyRayShadow (ports:=![0,1,2,3,4]) (ps:=![v,n,a,b,q])
    intro i;fin_cases i <;> first | exact ha | exact hb | exact hq | exact hn | exact hv
  | some r =>
    apply check_exec polySideOfMeet (ports:=sidePorts high)
      (ps:=if high then ![n,v,a,b,q,r] else ![v,n,a,b,q,r])
    intro i;cases high <;> fin_cases i <;>
      first | exact ha | exact hb | exact hq | exact hn | exact hv | exact hr

theorem Holds.move {i p} {u : State} (h : Holds s i p) (k : Stable s u) : Holds u i p := by
  cases p with
  | none => exact (k.args i).trans h
  | some p => exact Has.move h k

theorem Has.nonempty {i p} (h : Has s i p) : s.reg (arg i) ≠ .nil := by
  obtain ⟨_,_,e,_⟩ := h
  simp [e]

theorem test_exec {n r : Option TaggedPoint}
    (hv : Has s 0 v) (hn : Holds s 1 n) (ha : Has s 2 a) (hb : Has s 3 b)
    (hq : Has s 4 q) (hr : Holds s 5 r) :
    Returns (test high r.isNone) s
      (column high v a b q r || n.any fun w => side high v w a b q r) := by
  obtain ⟨t,go,k,e⟩ := column_exec (high:=high) hv ha hb hq hr
  let u := t.put 11 .nil
  have keep : Stable s u := k.put 11 _ (by decide)
  unfold Returns
  rw [test,Script.exec,go,Option.bind_some,Script.exec,
    show (Script.atom (.assignment (.clear 11)) : Code).exec t = some u from rfl,Option.bind_some]
  have out : u.reg 14 = bit (column high v a b q r) := by simp +decide [u,Store.put,e]
  have nil : u.reg 11 = .nil := rfl
  cases c : column high v a b q r <;> rw [c] at out
  · cases n with
    | none =>
      have miss : u.reg 1 = .nil := hn.move keep
      exact ⟨u,by simp [Script.exec,Comparison.target,out,nil,bit,miss],keep,out⟩
    | some w =>
      have hit : Has u 1 w := hn.move keep
      have ne : u.reg 1 ≠ .nil := hit.nonempty
      obtain ⟨f,run,save,res⟩ := side_exec (high:=high) (hv.move keep) hit
        (ha.move keep) (hb.move keep) (hq.move keep) (hr.move keep)
      exact ⟨f,by simp [Script.exec,Comparison.target,out,nil,bit,ne,run],keep.trans save,res⟩
  exact ⟨u,by simp [Script.exec,Comparison.target,out,nil,bit],keep,out⟩

end DCH.Unified.Merger.DisjointCore.Shadow
