module

public import DCH.Unified.Merger.PosState.MarkStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

namespace Marks
variable {h f g : Rows 10} {n : ℕ} {s : Mem} {d : Directory} {S : Finset Point}
  {xs : List Cell} {link : Fin 10}

theorem walk_runs (a : Live d S f h n s g) (on : Bool)
    (src : Copy.Source h (.report link) xs) (based : Based d xs)
    (sub : ∀ p ∈ xs.map Cell.point, p ∈ S) (cur : s.reg 0 = head xs) :
    ∃ t y, (walk link on).Runs s t (19*xs.length+1) (s.size+xs.length) ∧
      Live d S f h (n+xs.length) t y ∧ t.reg 9 = s.reg 9 ∧
      ∀ q ∈ S, if q ∈ xs.map Cell.point then Bit d y q on
        else y.lookup (d.base q) = g.lookup (d.base q) := by
  induction xs generalizing s n g with
  | nil =>
    refine ⟨s,g,?_,a,rfl,by simp⟩
    exact whileNeq_done (cur.trans a.nil.symm)
  | cons c cs ih =>
    obtain ⟨⟨r,l,b,z⟩,_,tail⟩ := src
    obtain ⟨u,k,go,au,next,root,bit,other⟩ := put_runs a link on (c:=c) cur l b
      (based _ List.mem_cons_self) (sub _ (by simp))
    obtain ⟨t,y,run,at',r9,result⟩ := ih au tail (fun _ m => based _ (.tail _ m))
      (fun _ m => sub _ (by simp [m])) (next.trans z)
    have diff : s.reg 0 ≠ s.reg 8 := by simp [cur,head,a.nil]
    rw [List.length_cons,show n+(cs.length+1) = n+1+cs.length by omega]
    refine ⟨t,y,(whileNeq_step (g:=8) diff go run).mono (by omega)
      (by have := go.output_size;omega),at',r9.trans root,?_⟩
    intro q mq
    specialize result q mq
    by_cases m : q ∈ cs.map Cell.point
    · simpa [m] using result
    rw [ite_eq_right m] at result
    by_cases e : q = c.point
    · subst q
      simp only [List.map_cons,List.mem_cons,true_or,ite_true,Bit,result]
      exact bit
    simpa [e,m] using result.trans (other _ mq e)

def start : Step 16 10 := .seqList [.clear 4,.clear 8]
def pass (field link : Fin 10) (on : Bool) : CertRefine.Program :=
  .seq 8 ((Step.read 9 field 0).toRoutine 8) (walk link on)

theorem pass_runs (a : Live d S f h n s g) (on : Bool)
    (src : Copy.Source h (.report link) xs) (based : Based d xs)
    (sub : ∀ p ∈ xs.map Cell.point, p ∈ S) {root : ℕ} {r : Row}
    (top : s.reg 9 = .ptr root) (lk : h.lookup root = some r)
    (field : Fin 10) (first : r field = head xs) :
    ∃ t y, (pass field link on).Runs s t (19*xs.length+3) (s.size+xs.length) ∧
      Live d S f h (n+xs.length) t y ∧ t.reg 9 = .ptr root ∧
      ∀ q ∈ S, if q ∈ xs.map Cell.point then Bit d y q on
        else y.lookup (d.base q) = g.lookup (d.base q) := by
  have rd : s.heap.lookup root = some r := a.heap ▸ under a.sep lk
  let u := s.put 0 (head xs)
  have ev : (Step.read 9 field 0).exec s = some u := by simp [Step.exec,top,rd,first,u]
  have clear : Live d S f h n u g :=
    ⟨by simpa +decide [u,Store.put] using a.log,a.ds,a.heap,a.sep,by simp +decide [u,Store.put,a.nil]⟩
  obtain ⟨t,y,run,live,save,result⟩ := walk_runs clear on src based sub (by simp [u,Store.put])
  have go : ((Step.read 9 field 0).toRoutine 8).Runs s u 1 s.size := (Step.sound _ _ ev).1
  exact ⟨t,y,(Routine.seq_runs 8 go run).mono (by omega)
    (by have : u.size = s.size := rfl;omega),live,by simp +decide [save,u,Store.put,top],result⟩
end Marks

end DCH.Unified.Merger.PosState
