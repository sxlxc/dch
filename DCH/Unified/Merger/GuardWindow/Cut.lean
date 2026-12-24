module

public import DCH.Unified.Merger.GuardWindow.Sites
public import DCH.Unified.Merger.MergerBands.Roof
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Cut
open SymbolicApply
abbrev Entries := List Patch.Entry

def before (x : ℝ) (a : Patch.Entry) := decide (a.2.pt.1 < x)
def rest (x : ℝ) (xs : Entries) := xs.dropWhile (before x)
def width (x : ℝ) (xs : Entries) := (xs.takeWhile (before x)).length

def probe : Step 16 10 :=
  .ifEq 0 8 (.clear 6) (.seq (.read 0 0 5) (.ifLt 5 4 (.read 0 4 0) (.clear 6)))

def scan : CertRefine.Program := repeatWhileNeq 6 8 8 (probe.toRoutine 8)

variable {s : Mem} {xs : Entries} {x : ℝ}

theorem scan_runs (rows : PatchListRows s.heap (patchNextWord xs) xs)
    (cur : s.reg 0 = patchNextWord xs) (bound : s.reg 4 = .scalar x)
    (nil : s.reg 8 = .nil) (more : s.reg 6 ≠ s.reg 8) :
    ∃ t, scan.Runs s t (7*width x xs+8) s.size ∧ t.heap = s.heap ∧
      t.reg 0 = patchNextWord (rest x xs) ∧
      PatchListRows s.heap (t.reg 0) (rest x xs) ∧
      ∀ i : Fin 16, i ≠ 0 → i ≠ 5 → i ≠ 6 → t.reg i = s.reg i := by
  induction xs generalizing s with
  | nil =>
    have ev : probe.exec s = some (s.put 6 .nil) := by
      simp [probe,Step.exec,cur,nil,patchNextWord]
    have stop : scan.Runs (s.put 6 .nil) (s.put 6 .nil) 1 s.size :=
      whileNeq_done (by simp +decide [Store.put,nil])
    refine ⟨_,(whileNeq_step more (Step.sound _ 8 ev).1 stop).mono
      (by change 5+2+1 ≤ 8;decide) (max_le (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)),rfl,?_,?_,?_⟩
    · simpa +decide [Store.put,rest] using cur
    · simpa +decide [Store.put,cur,rest] using rows
    intro i _ _ i6; simp [Store.put,i6]
  | cons a xs ih =>
    rcases a with ⟨i,p⟩
    obtain ⟨_,r,lk,pt,py,tag,next,tail,nd⟩ := rows
    rw [next] at tail
    let u := s.put 5 (.scalar p.pt.1)
    by_cases lt : p.pt.1 < x
    · let v := u.put 0 (patchNextWord xs)
      have ev : probe.exec s = some v := by
        simp +decide [probe,Step.exec,cur,nil,patchNextWord,lk,pt,Store.put,bound,lt,next,v,u]
      obtain ⟨t,go,eq,ret,chain,keep⟩ := ih (s:=v) tail (by simp [v,Store.put])
        (by simp +decide [v,u,Store.put,bound]) (by simp +decide [v,u,Store.put,nil])
        (by simpa +decide [v,u,Store.put] using more)
      have sub : rest x ((i,p)::xs) = rest x xs := by simp [rest,before,lt]
      rw [sub]
      refine ⟨t,(whileNeq_step more (Step.sound _ 8 ev).1 go).mono ?_
        (max_le (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)),eq,ret,chain,?_⟩
      · change 5+2+(7*width x xs+8) ≤ _
        simp [width,before,lt];omega
      intro j j0 j5 j6
      simp [keep j j0 j5 j6,v,u,Store.put,j0,j5]
    let v := u.put 6 .nil
    have ev : probe.exec s = some v := by
      simp +decide [probe,Step.exec,cur,nil,patchNextWord,lk,pt,Store.put,bound,lt,v,u]
    have stop : scan.Runs v v 1 s.size := whileNeq_done (by simp +decide [v,u,Store.put,nil])
    have ret : v.reg 0 = patchNextWord ((i,p)::xs) := by simp +decide [v,u,Store.put,cur]
    have sub : rest x ((i,p)::xs) = (i,p)::xs := by simp [rest,before,lt]
    rw [sub]
    refine ⟨v,(whileNeq_step more (Step.sound _ 8 ev).1 stop).mono
      (by change 5+2+1 ≤ _;omega) (max_le (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)),rfl,ret,?_,?_⟩
    · rw [ret]
      exact ⟨rfl,r,lk,pt,py,tag,next,by rw [next];exact tail,nd⟩
    intro j _ j5 j6; simp [v,u,Store.put,j5,j6]

end Cut

end DCH.Unified.Merger.GuardWindow
