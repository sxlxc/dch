module

public import DCH.Unified.Merger.GuardWindow.Path
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Crossing
open SymbolicApply Cut

def previous (xs : Entries) := patchNextWord xs.reverse

def left (x : ℝ) (past : Entries) : Entries → Word
  | [] => .nil
  | a::_ => if x < a.2.pt.1 then previous past else .nil

def probe : Step 16 10 :=
  .ifEq 0 8 (.seq (.clear 7) (.clear 6))
    (.seq (.read 0 0 5) (.ifLt 5 4 (.seq (.copy 0 2) (.read 0 4 0))
      (.seq (.ifLt 4 5 (.copy 2 7) (.clear 7)) (.clear 6))))

def scan : CertRefine.Program := repeatWhileNeq 6 8 8 (probe.toRoutine 8)

variable {s : Mem} {xs past : Entries} {x : ℝ}

theorem scan_runs (rows : PatchListRows s.heap (patchNextWord xs) xs)
    (cur : s.reg 0 = patchNextWord xs) (prev : s.reg 2 = previous past)
    (bound : s.reg 4 = .scalar x) (nil : s.reg 8 = .nil) (more : s.reg 6 ≠ s.reg 8) :
    let done := past ++ xs.takeWhile (before x)
    ∃ t, scan.Runs s t (12*width x xs+13) s.size ∧ t.heap = s.heap ∧
      t.reg 0 = patchNextWord (rest x xs) ∧ t.reg 2 = previous done ∧
      t.reg 7 = left x done (rest x xs) ∧ PatchListRows s.heap (t.reg 0) (rest x xs) ∧
      t.reg 1 = s.reg 1 ∧ t.reg 3 = s.reg 3 ∧ t.reg 8 = .nil := by
  induction xs generalizing s past with
  | nil =>
    let v := (s.put 7 .nil).put 6 .nil
    have ev : probe.exec s = some v := by simp [probe,Step.exec,cur,nil,patchNextWord,v]
    have stop : scan.Runs v v 1 s.size := whileNeq_done (by simp +decide [v,Store.put,nil])
    refine ⟨_,(whileNeq_step more (Step.sound _ 8 ev).1 stop).mono
      (by change 8+2+1 ≤ _;omega) (max_le (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)),rfl,?_⟩
    simp +decide [v,Store.put,rest,cur,nil,prev,left,rows]
  | cons a xs ih =>
    rcases a with ⟨i,p⟩
    have full := rows
    obtain ⟨_,r,lk,pt,_,_,next,tail,_⟩ := rows
    rw [next] at tail
    let u := s.put 5 (.scalar p.pt.1)
    by_cases lt : p.pt.1 < x
    · let v := (u.put 2 (.ptr i)).put 0 (patchNextWord xs)
      have ev : probe.exec s = some v := by
        simp +decide [probe,Step.exec,cur,nil,patchNextWord,lk,pt,Store.put,bound,lt,next,v,u]
      obtain ⟨t,go,eq,ret,a,b,c,d,e,n⟩ := ih (s:=v) (past:=past++[(i,p)]) tail
        (by simp [v,Store.put]) (by simp +decide [v,u,Store.put,previous,patchNextWord])
        (by simp +decide [v,u,Store.put,bound]) (by simp +decide [v,u,Store.put,nil])
        (by simpa +decide [v,u,Store.put] using more)
      refine ⟨t,(whileNeq_step more (Step.sound _ 8 ev).1 go).mono ?_
        (max_le (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)),eq,?_⟩
      · change 8+2+(12*width x xs+13) ≤ _
        simp [width,before,lt];omega
      simp only [List.append_assoc,List.singleton_append] at a b
      simp +decide [v,u,Store.put] at d e
      simp only [rest,List.dropWhile_cons,List.takeWhile_cons,before,decide_eq_true lt,↓reduceIte]
      exact ⟨ret,a,b,c,d,e,n⟩
    let v := (u.put 7 (if x < p.pt.1 then previous past else .nil)).put 6 .nil
    have ev : probe.exec s = some v := by
      by_cases gt : x < p.pt.1 <;>
        simp +decide [probe,Step.exec,cur,nil,patchNextWord,lk,pt,Store.put,bound,lt,v,u,gt,prev]
    have stop : scan.Runs v v 1 s.size := whileNeq_done (by simp +decide [v,u,Store.put,nil])
    refine ⟨v,(whileNeq_step more (Step.sound _ 8 ev).1 stop).mono
      (by change 8+2+1 ≤ _;omega) (max_le (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)),rfl,?_⟩
    simp +decide [v,u,Store.put,cur,rest,before,lt,left,prev,nil,full]

end Crossing

end DCH.Unified.Merger.GuardWindowBridge
