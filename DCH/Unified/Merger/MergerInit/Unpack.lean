module

public import DCH.Unified.Merger.MergerInit.Decode
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Native

open Packed Gaps
variable {s t u : S} {f : Rows 10} {xs : List Packed.Cell}

def single := seq first (seq (rRead 0 2 0) ((mkCol false).toRoutine 8))
def double := seq pair (seq pair ((mkCol true).toRoutine 8))
def test (k : ℕ) : Op := .seq (.read 0 0 9) (.const (2*k : ℕ) 15)
def unpack (k : ℕ) := seq ((test k).toRoutine 8) (ifEq 9 15 single double)

theorem single_runs (a : Good f s) (k : ℕ) (p : TaggedPoint)
    (b : Reads f (s.reg 0) (⟨k,p,p⟩::xs)) :
    ∃ t, Run f single s t 43 2 ∧ Keep s t ∧ Gaps.column t.g (t.reg 14) (.point p) ∧
      Reads f (t.reg 0) xs := by
  obtain ⟨i,w,e,l,tail⟩ := fetch b
  obtain ⟨v,one,x⟩ := pull_runs a e l 1 3 4 p (by simp [Packed.row]) (by simp [Packed.row]) (by simp [Packed.row])
  let u := v.put 0 w
  have rd : Run f (rRead 0 2 0) v u 1 0 := by
    have read := rRead_runs (v.mem f) 0 2 0 (x.zero.trans e) (one.ok.read _ _ l)
    rw [show Packed.row ⟨k,p,p⟩ w 2 = w by simp [Packed.row]] at read
    exact ⟨read,one.ok.put _ _ (by decide) (by decide),fun _ _ => id⟩
  have y : pt u 10 p := x.point.move rd.inc (by simp +decide [u,S.put])
  obtain ⟨run,keep,z⟩ := mkCol_runs rd.ok false y.valid (by simp)
  have mov : Keep v u := by
    intro j m;exact Function.update_of_ne (by intro h;subst j;revert m;decide) _ _
  obtain ⟨j,eq,pt'⟩ := y.move run.inc (j:=10) (by simp +decide [encoded,S.put])
  refine ⟨_,one.then (rd.then run),(x.keep.trans mov).trans keep,⟨fresh u f,?_,colRow u false,j,
    Finmap.lookup_insert _,?_,?_,pt'⟩,?_⟩
  · simp +decide [encoded,S.put]
  · simp [colRow]
  · simpa +decide [encoded,S.put,colRow] using eq
  rw [z];simpa [u,S.put] using tail

theorem double_runs (a : Good f s) (k : ℕ) (p q r v : TaggedPoint)
    (b : Reads f (s.reg 0) (⟨k,p,q⟩::⟨k,r,v⟩::xs)) :
    ∃ t, Run f double s t 117 5 ∧ Keep s t ∧ Gaps.column t.g (t.reg 14) (.meet p q r v) ∧
      Reads f (t.reg 0) xs := by
  obtain ⟨j,one,x,c⟩ := pair_runs a b
  obtain ⟨u,two,y,tail⟩ := pair_runs one.ok c
  have l := x.x.move two.inc y.w
  have h := x.y.move two.inc y.z
  obtain ⟨run,keep,z⟩ := mkCol_runs two.ok true y.y.valid (fun _ => ⟨y.x.valid,h.valid,l.valid⟩)
  obtain ⟨i₁,e₁,a₁⟩ := l.move run.inc (j:=13) (by simp +decide [encoded,S.put])
  obtain ⟨i₂,e₂,a₂⟩ := h.move run.inc (j:=12) (by simp +decide [encoded,S.put])
  obtain ⟨i₃,e₃,a₃⟩ := y.x.move run.inc (j:=11) (by simp +decide [encoded,S.put])
  obtain ⟨i₄,e₄,a₄⟩ := y.y.move run.inc (j:=10) (by simp +decide [encoded,S.put])
  refine ⟨_,one.then (two.then run),(x.keep.trans y.keep).trans keep,⟨fresh u f,?_,colRow u true,
    i₁,i₂,i₃,i₄,Finmap.lookup_insert _,?_,?_,?_,?_,?_,a₁,a₂,a₃,a₄⟩,by rw [z];exact tail⟩
  all_goals simp +decide [encoded,S.put,colRow] at e₁ e₂ e₃ e₄ ⊢
  all_goals assumption

theorem unpack_runs (a : Good f s) (k : ℕ) (x : SymX)
    (b : Reads f (s.reg 0) (Packed.column k x ++ xs)) :
    ∃ t, Run f (unpack k) s t 122 5 ∧ Keep s t ∧ Gaps.column t.g (t.reg 14) x ∧
      Reads f (t.reg 0) xs := by
  have check {c : Packed.Cell} {ys} (r : Reads f (s.reg 0) (c::ys)) :
      ∃ u, Run f ((test k).toRoutine 8) s u 3 0 ∧ Keep s u ∧
        Reads f (u.reg 0) (c::ys) ∧ (u.reg 9 = u.reg 15 ↔ c.kind = 2*k) := by
    obtain ⟨i,w,p,l,_⟩ := fetch r
    let u := (s.put 9 (.scalar c.kind)).put 15 (.scalar (2*k : ℕ))
    have lk : (s.g ∪ f).lookup i = _ := a.read _ _ l
    have ev : (test k).exec (s.mem f) = some (u.mem f) := by
      simp +decide [test,Step.exec,S.mem,Store.put,p,lk,Packed.row,u,S.put]
    refine ⟨u,⟨(Step.sound _ _ ev).1,(a.put _ _ (by decide) (by decide)).put _ _ (by decide)
      (by decide),fun _ _ => id⟩,?_,by simpa +decide [u,S.put] using r,?_⟩
    · intro j m
      have ne : j ≠ 9 ∧ j ≠ 15 := by simp [Fin.ext_iff] at m ⊢;omega
      simp [u,S.put,ne]
    simp +decide [u,S.put];norm_cast
  cases x with
  | point p =>
    change Reads f _ (⟨2*k,p,p⟩::xs) at b
    obtain ⟨u,go,h,c,e⟩ := check b
    obtain ⟨t,run,m,col,tail⟩ := single_runs go.ok _ _ c
    have cond : Run f (ifEq 9 15 single double) u t 44 2 :=
      ⟨(ifEq_true (e.mpr rfl) run.go).mono le_rfl (by omega),run.ok,run.inc⟩
    exact ⟨_,(go.then cond).mono (by decide) (by decide),h.trans m,col,tail⟩
  | meet p q r v =>
    change Reads f _ (⟨2*k+1,p,q⟩::⟨2*k+1,r,v⟩::xs) at b
    obtain ⟨u,go,h,c,e⟩ := check b
    obtain ⟨t,run,m,col,tail⟩ := double_runs go.ok _ _ _ _ _ c
    have cond : Run f (ifEq 9 15 single double) u t 118 5 :=
      ⟨(ifEq_false (e.not.mpr (Nat.succ_ne_self _)) run.go).mono le_rfl (by omega),run.ok,run.inc⟩
    exact ⟨_,go.then cond,h.trans m,col,tail⟩

end Native
end DCH.Unified.Merger.MergerInit
