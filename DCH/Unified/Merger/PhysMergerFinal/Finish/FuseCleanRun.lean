module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FusePinLoop
import Mathlib.Tactic

/-! Clear pins before replacing the covered shortcut list. The resulting physical and logical rows differ only through the compressed shortcut encoding. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}


open SpineCore

def preclear : Code :=
  .seq 8 (start.toRoutine 8) (.seq 8 pinSweep (rewind.toRoutine 8))
def replaceClean (d : Bool) : Code := .seq 8 preclear (replace d)

theorem preclear_runs (a : Reusable x I root h s.heap) (ok : Allowed x h)
    (lane : x.lane d = span pre l vs r tail) (west : l.shortcut = none)
    (east : r.shortcut = none) (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr)
    (tag : s.reg 2 = .ptr root) :
    ∃ t, preclear.Runs s t (19*(visibleInside vs).length+28) s.size ∧
      t.heap = rinse s.heap vs ∧ Reusable x I root (rinse h vs) t.heap ∧
      t.reg 0 = .ptr l.addr ∧ t.reg 1 = .ptr r.addr ∧ t.reg 2 = .ptr root := by
  let u := ((s.put 3 (.ptr l.addr)).put 4 (.scalar 1)).put 8 .nil
  have setup : start.exec s = some u := by simp [start,Step.seqList,Step.exec,u,lo]
  have one : (start.toRoutine 8).Runs s u 5 s.size := (Step.sound _ _ setup).1
  have loc : x.lane d = pre ++ l::(vs ++ r::tail) := by simp [lane,span]
  obtain ⟨v,run,valid,left,hp⟩ := pinSweep_runs (s:=u) a ok loc west east lo
    ⟨hi,tag,rfl,rfl⟩ le_rfl
  have reg : v.reg 3 = .ptr l.addr := left
  have back : (rewind.toRoutine 8).Runs v (v.put 0 (.ptr l.addr)) 1 v.size :=
    (Step.sound _ _ (by rw [rewind,Step.exec,reg])).1
  have size : u.size = s.size := rfl
  have pk := run.output_size
  have inc : vs ⊆ x.lane d := by intro v m; simp [loc,m]
  refine ⟨_,(Routine.seq_runs 8 one (Routine.seq_runs 8 run back)).mono (by omega) (by omega),
    hp,?_,rfl,valid.1,valid.2.1⟩
  change Reusable x I root (rinse h vs) v.heap
  rw [hp]
  exact a.rinse inc

theorem replaceClean_runs (a : Reusable x I root h s.heap) (ok : Allowed x h)
    (lane : x.lane d = span pre l vs r tail) (nonempty : vs ≠ [])
    (elig : ReadyRun x I d l r vs)
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (tag : s.reg 2 = .ptr root) :
    ∃ t c gone cs k m,
      (replaceClean d).Runs s t (58 * (visibleInside vs).length + 142) (s.size+3) ∧
      Model x (rinse h vs) root d l r vs gone cs k c m ∧
      Reusable (result x d cs c vs) I root m t.heap ∧
      (∀ᶠ τ in levels, ∀ gap : Opening x I d τ, matchesRun gap τ l r vs →
        ∃ w, Renewal x d cs c vs τ gap w) ∧
      t.reg 9 = .ptr c.addr ∧ t.reg 0 = .ptr l.addr ∧ t.reg 1 = .ptr r.addr ∧
      t.reg 2 = .ptr root := by
  obtain ⟨west,east⟩ := elig.tips a.state a.geometry lane nonempty
  obtain ⟨u,first,_,next_,old,stop,root'⟩ := preclear_runs a ok lane west east lo hi tag
  obtain ⟨t,c,gone,cs,k,m,go,proof⟩ := replace_run next_ lane nonempty elig old stop root'
  have size := first.output_size
  exact ⟨t,c,gone,cs,k,m,(Routine.seq_runs 8 first go).mono (by omega) (by omega),proof⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
