module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PendingRelease
public import DCH.Unified.Merger.DisjointCoreTwoPhase.BandJob
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete Cleanup
open scoped Classical

variable {s : State} {j : BandJob} {w : Word} {cut : BoundRec} {g : Heap}

def BandJob.leftHalf (j : BandJob) (cut : BoundRec) (w : Word) : TieBookWrapper.Row :=
  ![j.startL,w,.ptr j.lo.addr,.ptr cut.addr,.nil,.nil,.nil,.ptr j.lo.addr,.ptr j.lo.addr,.nil]

theorem matchEnd_runs (cur : saved s (arg 3) = .ptr j.addr) (zero : saved s (arg 9) = .nil)
    (pending : saved s pendingEq = .ptr j.hi.addr) (right : j.startR = .ptr j.hi.vertex.addr)
    (lk : s.heap.lookup j.addr = some (j.leftHalf cut w))
    (hi : s.heap.lookup j.hi.addr = some (boundRow j.hi)) :
    ∃ t, ((Step.seq matchEnd pushBandJob).toRoutine (port 27)).Runs s t 19 s.size ∧
      t.heap = s.heap.insert j.addr (j.packed w (saved s (cell 25))) ∧
      saved t (arg 3) = w ∧ saved t (cell 25) = .ptr j.addr ∧ saved t pendingEq = .nil ∧
      ∀ i, i ≠ arg 3 → i ≠ cell 25 → i ≠ pendingEq → saved t i = saved s i := by
  let u := ((s.put (port 1) (.ptr j.hi.vertex.addr)).put (slot pendingEq) .nil).put
    (port 0) (.ptr j.addr)
  let t : State := ⟨((u.put (slot (arg 3)) w).put (slot (cell 25)) (.ptr j.addr)).reg,
    s.heap.insert j.addr (j.packed w (saved s (cell 25)))⟩
  have row : Function.update (Function.update (Function.update (Function.update (Function.update
      (j.leftHalf cut w) 3 (.ptr j.hi.addr)) 4 (.ptr j.hi.vertex.addr)) 8 .nil) 6 (.ptr j.addr))
        9 (saved s (cell 25)) = j.packed w (saved s (cell 25)) := by
    rw [BandJob.packed,right];funext i;fin_cases i <;> rfl
  rw [reg_saved] at cur zero pending
  have ev : (Step.seq matchEnd pushBandJob).exec s = some t := by
    have pos : j.leftHalf cut w 1 = w := rfl
    have v : boundRow j.hi .nil 4 = .ptr j.hi.vertex.addr := rfl
    rw [reg_saved] at row
    simp +decide [Step.exec,matchEnd,pushBandJob,Step.seqList,Store.put,cur,zero,pending,
      lk,hi,pos,v,t,u,reg_saved,
      slots_ne (by decide : (arg 3).val ≠ pendingEq.val),
      slots_ne (by decide : (cell 25).val ≠ pendingEq.val),
      slots_ne (by decide : (cell 25).val ≠ (arg 3).val),row]
  refine ⟨t,(Step.sound _ _ ev).1,rfl,?_,Function.update_self ..,?_,?_⟩
  · simp (disch := apply slots_ne;decide) only [t,Store.put,reg_saved,Function.update_of_ne,Function.update_self]
  · simp (disch := first | exact apart _ _ | apply slots_ne;decide) only
      [t,u,Store.put,reg_saved,Function.update_of_ne,Function.update_self]
  intro i a b c
  simp only [t,u,reg_saved,Store.put,Function.update_of_ne (apart _ _),
    Function.update_of_ne (slots_ne (fun e => a (Fin.ext e))),
    Function.update_of_ne (slots_ne (fun e => b (Fin.ext e))),
    Function.update_of_ne (slots_ne (fun e => c (Fin.ext e)))]

theorem finishPair_runs (cur : saved s (arg 3) = .ptr j.addr) (zero : saved s (arg 9) = .nil)
    (pending : saved s pendingEq = .ptr j.hi.addr) (right : j.startR = .ptr j.hi.vertex.addr)
    (own : isolated cut .nil) (part : Split s.heap (descriptor cut .nil) g)
    (lk : g.lookup j.addr = some (j.leftHalf cut w))
    (hi : g.lookup j.hi.addr = some (boundRow j.hi)) :
    ∃ t, finishPair.Runs s t 91 s.size ∧
      t.heap = g.insert j.addr (j.packed w (saved s (cell 25))) ∧
      saved t (arg 3) = w ∧ saved t (cell 25) = .ptr j.addr ∧ saved t pendingEq = .nil ∧
      ∀ i, i ≠ arg 3 → i ≠ cell 25 → i ≠ pendingEq → saved t i = saved s i := by
  let v := s.put (port 0) (.ptr cut.addr)
  have one := rRead_runs s (slot (arg 3)) 3 (port 0) cur ((swapSplit part).read lk)
  obtain ⟨u,two,eq,bank⟩ := releaseEnd_runs (s:=v) (d:=cut) (by simp [v,Store.put]) own part
  have keep : saved u = saved s := by rw [bank];funext i;exact Function.update_of_ne (apart i 0) ..
  obtain ⟨t,three,hp,more,head,nil,save⟩ := matchEnd_runs (s:=u) (j:=j) (cut:=cut) (w:=w) (by rw [keep,cur])
    (by rw [keep,zero]) (by rw [keep,pending]) right (eq.symm ▸ lk) (eq.symm ▸ hi)
  rw [eq,keep] at hp
  exact ⟨t,(Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) two three)).mono
    le_rfl (max_le le_rfl (max_le le_rfl two.output_size)),hp,more,head,nil,
    fun i a b c => (save i a b c).trans (congrFun keep i)⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
