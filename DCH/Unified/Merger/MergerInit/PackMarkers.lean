module

public import DCH.Unified.Merger.MergerInit.PackCuts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Packed

open Machine
def marker (m : Marker) := column 4 m.origin ++ column 5 m.left ++ column 6 m.right

def saveMarker : CertRefine.Program :=
  .seq 8 (rCopy 0 2) (.seq 8 (grab 6 1) (.seq 8 (grab 5 0) (.seq 8 (grab 4 3) (rRead 0 1 2))))

variable {s : Mem} {f : Rows 10} {xs : List Cell} {i : ℕ} {r : Row} {m : Marker}

theorem saveMarker_runs (a : Out f s xs) (ptr : s.reg 0 = .ptr i) (lk : f.lookup i = some r)
    (o : Gaps.column f (r 3) m.origin) (x : Gaps.column f (r 0) m.left)
    (y : Gaps.column f (r 1) m.right) :
    ∃ t, saveMarker.Runs s t 252 (s.size+6) ∧ Out f t (marker m ++ xs) ∧
      t.reg 0 = s.reg 0 ∧ t.reg 2 = r 1 := by
  let u := s.put 2 (s.reg 0)
  have b : Out f u xs := a.keep rfl (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put])
  have p : u.reg 2 = .ptr i := by simp [u,Store.put,ptr]
  obtain ⟨v,go,c,l,k⟩ := grab_runs b p lk 6 1 y
  obtain ⟨w,run,d,h,j⟩ := grab_runs c (k.trans p) lk 5 0 x
  obtain ⟨t,done,z,e,_⟩ := grab_runs d (j.trans (k.trans p)) lk 4 3 o
  have hd : t.reg 0 = s.reg 0 := e.trans (h.trans (l.trans (by simp +decide [u,Store.put])))
  have last := rRead_runs t 0 1 2 (hd.trans ptr) (z.inc _ _ lk)
  have sv : v.size ≤ s.size+2 := go.output_size
  have sw := run.output_size
  have st := done.output_size
  have all := Routine.seq_runs 8 (rCopy_runs s 0 2) (Routine.seq_runs 8 go (Routine.seq_runs 8 run
    (Routine.seq_runs 8 done last)))
  have su : u.size = s.size := rfl
  simp only [marker,List.append_assoc]
  exact ⟨_,all.mono (by decide) (by omega),z.keep rfl
    (by simp +decide [Store.put]) (by simp +decide [Store.put]),by simp +decide [Store.put,hd],
    by simp [Store.put]⟩

def choose := seq (lift (rConst (-1) 7)) (branch 2 8 (lift (rCopy 7 6))
  (seq (lift (rRead 0 0 3)) (compareCols 2 3 6)))

variable {prev : Option SymX}

theorem choose_runs (a : Out f s xs) (ptr : s.reg 0 = .ptr i) (lk : f.lookup i = some r)
    (x : Gaps.column f (r 0) m.left) (old : Selection.Previous f (s.reg 2) prev) :
    ∃ t, Run choose s t (symCmpXClock+11) s.size ∧ Out f t xs ∧ t.reg 0 = s.reg 0 ∧
      t.reg 2 = s.reg 2 ∧ (t.reg 6 = t.reg 7 ↔ accept prev m) := by
  let u := s.put 7 (.scalar (-1))
  have first := bank (rConst_runs (F:=10) s (-1) 7)
  cases prev with
  | none =>
    have eq : u.reg 2 = u.reg 8 := by simp +decide [u,Store.put,a.nil,show s.reg 2 = .nil from old]
    refine ⟨u.put 6 (u.reg 7),?_,a.keep rfl ?_ ?_,?_,?_,?_⟩
    · unfold choose
      apply Run.mono (first.then (cond (b:=true) (by simp; exact eq) (bank (rCopy_runs u 7 6))))
        (by omega) (max_le le_rfl (max_le le_rfl le_rfl))
    all_goals simp +decide [u,Store.put,accept]
  | some p =>
    let v := u.put 3 (r 0)
    have past : Gaps.column f (s.reg 2) p := old
    have l : Gaps.column v.heap (v.reg 2) p := by
      simpa +decide [u,v,Store.put] using Selection.col_mono past a.inc
    have z : Gaps.column v.heap (v.reg 3) m.left := by
      simpa +decide [u,v,Store.put] using Selection.col_mono x a.inc
    have rd := bank (rRead_runs u 0 0 3 (a:=i) (by simp +decide [u,Store.put,ptr]) (a.inc _ _ lk))
    have run := rd.then (compareCols_runs 6 l z)
    obtain ⟨_,p',_⟩ := past
    have ne : u.reg 2 ≠ u.reg 8 := by simp +decide [u,Store.put,p',a.nil]
    refine ⟨v.put 6 (value (symCmpX p m.left)),?_,a.keep rfl ?_ ?_,?_,?_,?_⟩
    · unfold choose
      apply Run.mono (first.then (cond (b:=false) (by simp; exact ne) run))
        (by omega) (max_le le_rfl (max_le le_rfl (max_le le_rfl le_rfl)))
    · simp +decide [v,u,Store.put]
    · simp +decide [v,u,Store.put]
    · simp +decide [v,u,Store.put]
    · simp +decide [v,u,Store.put]
    simp +decide [v,u,Store.put,accept,symLtX]
    exact value_inj _ .lt

end Packed
end DCH.Unified.Merger.MergerInit
