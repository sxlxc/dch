module

public import DCH.Unified.Merger.MergerInit.KeepMarkers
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

def twoCols (k : ℕ) (dst : R) : Code := seq (unpack k) (seq (rCopy 14 dst) (unpack (k+1)))

theorem twoCols_runs (a : Good f s) (k : ℕ) (dst : R) (lo : 1 ≤ dst.val) (hi : dst.val ≤ 4)
    (x y : SymX) (b : Reads f (s.reg 0) (Packed.column k x ++ Packed.column (k+1) y ++ xs)) :
    ∃ t, Run f (twoCols k dst) s t 247 10 ∧ Top s t ∧
      (∀ i : R, 1 ≤ i.val → i.val < dst.val → t.reg i = s.reg i) ∧
      Gaps.column t.g (t.reg dst) x ∧ Gaps.column t.g (t.reg 14) y ∧ Reads f (t.reg 0) xs := by
  rw [List.append_assoc] at b
  obtain ⟨v,one,q,p,c⟩ := unpack_runs a k x b
  let u := v.put dst (v.reg 14)
  have cp : Run f (rCopy 14 dst) v u 1 0 :=
    ⟨rCopy_runs _ _ _,one.ok.put _ _ (by omega) (by intro e;subst dst;revert hi;decide),fun _ _ => id⟩
  have save (i : R) (ne : i ≠ dst) : u.reg i = v.reg i := Function.update_of_ne ne _ _
  obtain ⟨t,two,r,h,d⟩ := unpack_runs cp.ok (k+1) y (by
    rw [save 0 (by intro e;subst dst;revert lo;decide)];exact c)
  refine ⟨_,one.then (cp.then two),q.top.trans (Top.trans ?_ r.top),?_,?_,h,d⟩
  · exact fun i l _ => save i (fun e => by subst dst;omega)
  · intro i l m;have z : 1 ≤ i.val ∧ i.val ≤ 8 := by omega
    exact (r i (.inl z)).trans ((save i (by intro e;subst dst;omega)).trans (q i (.inl z)))
  rw [r dst (.inl ⟨lo,by omega⟩),show u.reg dst = v.reg 14 by simp [u,S.put]]
  exact Selection.col_mono p (cp.then two).inc

def pushExit : Op := .seqList [.alloc 9,.write 9 0 4,.write 9 1 14,.write 9 2 3,.write 9 9 25,
  .copy 9 3,.copy 9 25]

variable {es : List Exit}
def entryRow (s : S) : Row :=
  Function.update (directoryRow (s.reg 4) (s.reg 14) (s.reg 3)) 9 (s.reg 25)

theorem exit_runs (a : Good f s) (x y : SymX) (lo : Gaps.column s.g (s.reg 4) x)
    (hi : Gaps.column s.g (s.reg 14) y) (e : Entries s.g .nil es (s.reg 3)) :
    ∃ t, Run f (pushExit.toRoutine 8) s t 13 1 ∧ Top s t ∧
      t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧ t.reg 2 = s.reg 2 ∧
      Entries t.g .nil (es ++ [(x,y)]) (t.reg 3) := by
  let j := fresh s f
  let t : S := ⟨(((s.put 9 (.ptr j)).put 3 (.ptr j)).put 25 (.ptr j)).reg,s.g.insert j (entryRow s)⟩
  have ev : pushExit.exec (s.mem f) = some (t.mem f) := by
    simp +decide [pushExit,Step.seqList,Step.exec,t,S.mem,S.put,Store.put,j,fresh,entryRow,directoryRow]
    exact rows_insert_union (newF s f)
  have top : Top s t := by
    intro i l n
    have ne : i ≠ 9 ∧ i ≠ 3 := by simp [Fin.ext_iff];omega
    simp [t,S.put,n,ne]
  have safe : ∀ i, Valid s.g (entryRow s i) := by
    have z : Valid s.g (s.reg 25) := a.head (a:=9) (b:=9) (by decide)
    have va := colValid lo;have vb := colValid hi;have vc := entValid e
    intro i;fin_cases i <;> simp [entryRow,directoryRow,Valid] <;> assumption
  have good : Good f t := a.push (a:=9) (b:=9) (v:=entryRow s) (by decide) (new s f)
    (by simp [entryRow];rfl) safe rfl (auxHeads top (by simp [t,j,S.put])) (by simp +decide [t,S.put])
  have inc : HeapSub s.g t.g := Selection.grow (newG s f)
  refine ⟨t,⟨(Step.sound _ _ ev).1,good,inc⟩,top,?_,?_,?_,?_⟩
  · simp +decide [t,S.put]
  · simp +decide [t,S.put]
  · simp +decide [t,S.put]
  rw [show t.reg 3 = .ptr j by simp +decide [t,S.put]]
  exact Selection.append_entry (m:=⟨x,x,y⟩) (e.mono inc) (r:=entryRow s) (Finmap.lookup_insert _)
    (by simpa [entryRow,directoryRow] using Selection.col_mono lo inc)
    (by simpa [entryRow,directoryRow] using Selection.col_mono hi inc) (by simp [entryRow,directoryRow])

end Native
end DCH.Unified.Merger.MergerInit
