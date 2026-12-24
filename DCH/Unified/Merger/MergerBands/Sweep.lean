module

public import DCH.Unified.Merger.MergerBands.Gaps
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Gaps
open SymbolicCreate

def exits : Step 16 10 := .seqList [.read 2 0 6,.read 2 1 5,.read 2 2 2]
def pair : CertRefine.Program := .seq 8 (exits.toRoutine 8)
  (.seq 8 (push.toRoutine 8) (.seq 8 (rCopy 6 5) (push.toRoutine 8)))
def sweep : CertRefine.Program := .seq 8 (repeatWhileNeq 2 8 8 pair)
  (.seq 8 (rCopy 3 5) (push.toRoutine 8))

variable {f base : Rows 10} {w : Word} {lo hi : SymX} {ds es : List SymGap} {s : Mem}

private theorem parts (items : Selections base lo w hi ds)
    (a : Out s f base es) (cur : s.reg 2 = w) (l : column base (s.reg 3) lo)
    (h : column base (s.reg 4) hi) :
    ∃ q t k, (repeatWhileNeq 2 8 8 pair).Runs s q k (s.size+ds.length) ∧
      (Routine.seq 8 (rCopy 3 5) (push.toRoutine 8)).Runs q t 13 (s.size+ds.length) ∧
      k+14 ≤ 19*ds.length ∧
      Out t f base (ds ++ es) ∧ t.reg 0 = s.reg 0 := by
  induction items generalizing s es with
  | nil hi =>
    let u := s.put 5 (s.reg 3)
    have b : Out u f base es := a.keep rfl (by simp [u,Store.put]) (by simp [u,Store.put])
    obtain ⟨t,go,out,_,save⟩ := push_runs (x:=lo) (y:=hi) b (by simp [u,Store.put,l])
      (by simpa [u,Store.put] using h)
    have stop : (repeatWhileNeq 2 8 8 pair).Runs s s 1 s.size :=
      whileNeq_done (cur.trans a.nil.symm)
    exact ⟨s,t,1,stop.mono le_rfl (Nat.le_add_right ..),
      (Routine.seq_runs 8 (rCopy_runs s 3 5) go).mono le_rfl
        (by have : u.size = s.size := rfl;rw [List.length_singleton];omega),
      by rw [List.length_singleton];omega,
      out,(save 0 (by decide) (by decide) (by decide)).trans (by simp [u,Store.put])⟩
  | @step i r x y j k hi ds lk left right lx hy _ ih =>
    let u := ((s.put 6 (.ptr j)).put 5 (.ptr k)).put 2 (r 2)
    have ev : exits.exec s = some u := by
      simp +decide [exits,Step.seqList,Step.exec,cur,a.read _ _ (a.inc _ _ lk),left,right,u,Store.put]
    have read : (exits.toRoutine 8).Runs s u 5 s.size := (Step.sound _ _ ev).1
    have b : Out u f base es := a.keep rfl (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put])
    obtain ⟨v,one,c,vy,sv⟩ := push_runs (x:=y) (y:=hi) b
      ⟨k,by simp +decide [u,Store.put],hy⟩ (by simpa +decide [u,Store.put] using h)
    let z := v.put 5 (v.reg 6)
    have e : Out z f base (⟨y,hi⟩::es) := c.keep rfl (by simp [z,Store.put]) (by simp [z,Store.put])
    obtain ⟨p,two,d,px,sp⟩ := push_runs (x:=x) (y:=y) e
      ⟨j,by simp +decide [z,Store.put,sv 6 (by decide) (by decide) (by decide),u],lx⟩
      ⟨k,by simp +decide [z,Store.put,vy,u],hy⟩
    have save (q : Fin 16) (hq : q.val ≤ 3) : p.reg q = u.reg q ∨ q = 1 := by
      by_cases eq : q = 1
      · exact .inr eq
      left
      rw [sp q eq (by omega) (by omega)]
      simp [z,Store.put,show q ≠ 5 by omega,sv q eq (by omega) (by omega)]
    have low (q : Fin 16) (hq : q.val ≤ 3) (ne : q ≠ 1) := (save q hq).resolve_right ne
    obtain ⟨q,t,n,go,fin,bound,out,keep⟩ := ih d
      (by rw [low 2 (by decide) (by decide)];simp [u,Store.put])
      (by rw [low 3 (by decide) (by decide)];simpa +decide [u,Store.put] using l)
      ⟨j,px.trans (by simp +decide [z,Store.put,sv 6 (by decide) (by decide) (by decide),u]),lx⟩
    have us : u.size = s.size := rfl
    have zs : z.size = v.size := rfl
    have sz := one.output_size
    have ps := two.output_size
    have step : pair.Runs s p 31 (s.size+2) :=
      (Routine.seq_runs 8 read (Routine.seq_runs 8 one (Routine.seq_runs 8
        (rCopy_runs v 6 5) two))).mono le_rfl (by omega)
    have ne : s.reg 2 ≠ s.reg 8 := by simp [cur,a.nil]
    have extend := whileNeq_step (g:=8) ne step go
    simp only [List.length_append,List.length_cons,List.length_nil,List.append_assoc,List.cons_append,List.nil_append]
    refine ⟨q,t,_,extend.mono le_rfl (by omega),fin.mono le_rfl (by omega),by omega,out,?_⟩
    rw [keep,low 0 (by decide) (by decide)]
    simp +decide [u,Store.put]

theorem sweep_runs (items : Selections base lo w hi ds)
    (a : Out s f base es) (cur : s.reg 2 = w) (l : column base (s.reg 3) lo)
    (h : column base (s.reg 4) hi) :
    ∃ t, sweep.Runs s t (19*ds.length) (s.size + ds.length) ∧
      Out t f base (ds ++ es) ∧ t.reg 0 = s.reg 0 := by
  obtain ⟨q,t,k,loop,fin,bound,rest⟩ := parts items a cur l h
  exact ⟨t,(Routine.seq_runs 8 loop fin).mono (by omega) (by omega),rest⟩

end Gaps
end DCH.Unified.Merger.MergerBands
