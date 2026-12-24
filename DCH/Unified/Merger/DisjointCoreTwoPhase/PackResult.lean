module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PackAll
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open DCH.Unified.JoinDelete
open FingerTree24Mut (Step)
open scoped Classical

variable {side : Bool}
open Fusion Engine

variable {s : State} {f : Heap} {a : Phase.Queue} {jobs kept : List SiteData}

/-- Job credits and the untouched reserves of the bypassed cells are
disjoint. A fresh reverse record replaces each released joined wrapper. -/
theorem packAll_with_spans {rs : List ReverseSpan}
    (spans : jobs.Forall₂ (AvailableSpan f) rs)
    (rows : Mixed f s.heap (saved s (arg 3)) a.done jobs kept)
    (zero : saved s (arg 9) = .nil) (start : saved s (cell 31) = .nil) :
    ∃ t js g, packAllRoutine.Runs s t (110*a.done.length+3) s.size ∧
      t.size = s.size ∧ TapeAt t a g js ∧
      Retained f .nil g (saved t (cell 31)) kept.reverse ∧ jobs.reverse.Forall₂ Represents js ∧
      credit js + archiveReserve kept.reverse ≤ archiveReserve a.done ∧
      js.length + kept.length = a.done.length ∧
      saved t (arg 3) = .nil ∧ rs.reverse.Forall₂ PackedSpan js ∧ PackPreserved s t := by
  let u := s.put (slot (cell 25)) .nil
  have one : ((Step.clear (slot (cell 25)) : Step R_tp 10).toRoutine (port 27)).Runs s u 1 s.size :=
    (Step.sound _ _ rfl).1
  have keep (k : Fin R_core) (d : k.val ≠ (cell 25).val) : saved u k = saved s k :=
    Function.update_of_ne (slots_ne d) ..
  have part : Split u.heap s.heap ∅ := ⟨Finmap.union_empty.symm,rows_disjoint_comm (TieBookWrapper.emptySep _)⟩
  have tape : Tape ∅ (saved u (cell 25)) [] := by rw [reg_saved];simp [u,Store.put];exact .nil
  obtain ⟨t,js,g,go,sz,last,out,ret,rep,aligned,save⟩ := packLoop_runs (old:=[]) rows part
    (keep _ (by decide)) ((keep _ (by decide)).trans zero) tape
    (by simp) .nil le_rfl .nil spans .nil
  rw [List.append_nil] at rep aligned
  rw [List.append_nil,keep _ (by decide),start] at ret
  have len := rep.length_eq
  rw [List.length_reverse] at len
  have fee : credit js ≤ archiveReserve jobs := by simpa [archiveReserve] using out.transfer
  obtain ⟨budget,count⟩ := rows.reserve
  exact ⟨t,js,g,(Routine.seq_runs (port 27) one go).mono (by omega) (max_le le_rfl le_rfl),
    sz,⟨out.rows,out.paths,by omega⟩,ret,rep,by rw [reverse_reserve];omega,by omega,last,aligned,
    fun i hi c n => (save _ hi c n).trans (keep _ (fun eq => c (Fin.ext eq)))⟩

theorem packAll_handles_all
    (rows : Mixed f s.heap (saved s (arg 3)) a.done jobs kept)
    (zero : saved s (arg 9) = .nil) (start : saved s (cell 31) = .nil) :
    ∃ t js g, packAllRoutine.Runs s t (110*a.done.length+3) s.size ∧
      t.size = s.size ∧ TapeAt t a g js ∧
      Retained f .nil g (saved t (cell 31)) kept.reverse ∧ jobs.reverse.Forall₂ Represents js ∧
      credit js + archiveReserve kept.reverse ≤ archiveReserve a.done ∧
      js.length + kept.length = a.done.length ∧
      saved t (arg 3) = .nil ∧ PackPreserved s t := by
  obtain ⟨_,spans⟩ := rows.available
  obtain ⟨t,js,g,go,sz,out,ret,rep,fee,len,stop,_,save⟩ := packAll_with_spans spans rows zero start
  exact ⟨t,js,g,go,sz,out,ret,rep,fee,len,stop,save⟩

theorem packAndFuse_mixed (side : Bool)
    (rows : Mixed f s.heap (saved s (arg 3)) a.done jobs kept)
    (zero : saved s (arg 9) = .nil) (start : saved s (cell 31) = .nil) :
    ∃ v js g xs ys k, (packAndFuse side).Runs s v k (s.size + space js) ∧
      Fused side v g js xs ys ∧ Retained f .nil g (saved v (cell 31)) kept.reverse ∧
      jobs.reverse.Forall₂ Represents js ∧
      k + archiveReserve xs + archiveReserve ys + archiveReserve kept.reverse ≤
        archiveReserve a.done + 110*a.done.length + charges js + 13 ∧
      ((∀ j ∈ js, Job.endpoints j f) →
        (∀ z ∈ kept.reverse ++ xs.reverse, Clean v.heap z) ∧ Worklist v.heap ys.reverse) := by
  obtain ⟨t,js,g,one,sz,out,ret,rep,budget,_⟩ := packAll_handles_all rows zero start
  obtain ⟨h,tape,split⟩ := out.rows
  obtain ⟨v,xs,ys,k,two,made,_,_,stop,list,chain,nil,bank,fee⟩ :=
    fuseAllRoutine_runs side tape split out.paths
  refine ⟨v,js,g,xs,ys,_,(Routine.seq_runs (port 27) one two).mono le_rfl (by omega),
    ⟨made,stop,list,chain,nil⟩,by rw [bank _ (by unfold Protected;decide)];exact ret,rep,by omega,?_⟩
  intro endpoints
  obtain ⟨inc,clean,_,work⟩ := made.rows (fun j m => Job.endpoints_mono (endpoints j m) ret.rows.1)
  refine ⟨?_,by simpa using work [] trivial rfl⟩
  intro z m
  exact (List.mem_append.mp m).elim (fun h => (ret.rows.2.2 z h).mono inc)
    (fun h => clean z (List.mem_reverse.mp h))

end DCH.Unified.Merger.DisjointCoreTwoPhase
