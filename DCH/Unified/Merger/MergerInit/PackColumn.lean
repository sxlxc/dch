module

public import DCH.Unified.Merger.MergerInit.Packed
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

def emit (k : ℕ) (i j : Fin 10) : CertRefine.Program :=
  .seq 8 ((Step.seq (.read 3 i 4) (.read 3 j 5)).toRoutine 8) ((push k).toRoutine 8)

def kind : Step 16 10 := .seq (.read 3 0 6) (.const 0 7)
def encodeX (k : ℕ) : CertRefine.Program := .seq 8 (kind.toRoutine 8)
  (ifEq 6 7 (emit (2*k) 1 1) (.seq 8 (emit (2*k+1) 3 4) (emit (2*k+1) 1 2)))

variable {s t : Mem} {f : Rows 10} {xs : List Cell}

theorem emit_runs (a : Out f s xs) {r : Row} {j : ℕ} (ptr : s.reg 3 = .ptr j)
    (lk : f.lookup j = some r) (k : ℕ) (i l : Fin 10) {x y : TaggedPoint}
    (p : Machine.point f (r i) x) (q : Machine.point f (r l) y) :
    ∃ t, (emit k i l).Runs s t 37 (s.size+1) ∧ Out f t (⟨k,x,y⟩::xs) ∧ Keep s t := by
  let u := (s.put 4 (r i)).put 5 (r l)
  have ev : (Step.seq (.read 3 i 4) (.read 3 l 5)).exec s = some u := by
    simp +decide [Step.exec,ptr,a.inc _ _ lk,u,Store.put]
  have out : Out f u xs := a.keep rfl (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put])
  obtain ⟨v,go,b,keep⟩ := push_runs out k (p:=x) (q:=y)
    (by simpa +decide [u,Store.put] using p) (by simpa [u,Store.put] using q)
  exact ⟨_,(Routine.seq_runs 8 (Step.sound _ _ ev).1 go).mono le_rfl (max_le (Nat.le_succ _) le_rfl),
    b,⟨keep.zero.trans (by simp +decide [u,Store.put]),keep.two.trans (by simp +decide [u,Store.put]),keep.three.trans (by simp +decide [u,Store.put])⟩⟩

theorem Keep.trans {v : Mem} (a : Keep s t) (b : Keep t v) : Keep s v :=
  ⟨b.zero.trans a.zero,b.two.trans a.two,b.three.trans a.three⟩

theorem encodeX_runs (a : Out f s xs) (k : ℕ) {x : SymX} (col : Gaps.column f (s.reg 3) x) :
    ∃ t, (encodeX k).Runs s t 80 (s.size+2) ∧ Out f t (column k x ++ xs) ∧ Keep s t := by
  obtain ⟨j,ptr,cl⟩ := col
  have beginRead (r : Row) (lk : f.lookup j = some r) :
      let u := (s.put 6 (r 0)).put 7 (.scalar 0)
      (kind.toRoutine 8).Runs s u 3 s.size ∧ Out f u xs ∧ Keep s u ∧
        u.reg 6 = r 0 ∧ u.reg 7 = .scalar 0 := by
    refine ⟨(Step.sound _ _ ?_).1,a.keep rfl ?_ ?_,⟨?_,?_,?_⟩,?_,?_⟩
    all_goals simp +decide [kind,Step.exec,ptr,a.inc _ _ lk,Store.put]
  cases x with
  | point p =>
    obtain ⟨r,l,lk,zero,e,pt⟩ := cl
    obtain ⟨go,b,save,u,v⟩ := beginRead r lk
    obtain ⟨t,run,out,z⟩ := emit_runs b (save.three.trans ptr) lk (2*k) 1 1 ⟨_,e,pt⟩ ⟨_,e,pt⟩
    refine ⟨t,?_,out,save.trans z⟩
    unfold encodeX
    apply Routine.Runs.mono (Routine.seq_runs 8 go (ifEq_true (u.trans (zero.trans v.symm)) run))
      (by decide)
    change max s.size (max s.size (s.size+1)) ≤ _;omega
  | meet p q u v =>
    obtain ⟨r,i,l,m,n,lk,one,e,g,h,jp,a₁,a₂,a₃,a₄⟩ := cl
    obtain ⟨go,b,save,x,y⟩ := beginRead r lk
    obtain ⟨w,run,out,z⟩ := emit_runs b (save.three.trans ptr) lk (2*k+1) 3 4 ⟨_,h,a₃⟩ ⟨_,jp,a₄⟩
    obtain ⟨t,last,o,kept⟩ := emit_runs out ((save.trans z).three.trans ptr) lk (2*k+1) 1 2 ⟨_,e,a₁⟩ ⟨_,g,a₂⟩
    have ne : ((s.put 6 (r 0)).put 7 (.scalar 0)).reg 6 ≠ ((s.put 6 (r 0)).put 7 (.scalar 0)).reg 7 := by
      rw [x,y,one];simp
    have sz : w.size ≤ s.size+1 := run.output_size
    refine ⟨t,?_,o,(save.trans z).trans kept⟩
    unfold encodeX
    apply Routine.Runs.mono (Routine.seq_runs 8 go (ifEq_false ne (Routine.seq_runs 8 run last))) (by decide)
    change max s.size (max s.size (max (s.size+1) (w.size+1))) ≤ _;omega

end Packed
end DCH.Unified.Merger.MergerInit
