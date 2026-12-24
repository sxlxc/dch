module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.RetiredSites
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CoalesceCode
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete Cleanup
open scoped Classical

variable {s : State} {g h : Heap} {d : BoundRec} {w : Word}

theorem releaseEnd_runs (cur : s.reg (port 0) = .ptr d.addr) (own : isolated d .nil)
    (part : Split s.heap (descriptor d .nil) g) :
    ∃ t, releaseEnd.Runs s t 69 s.size ∧ t.heap = g ∧ saved t = saved s := by
  have child : endpoint.lift.owns ((low s).reg 0) (descriptor d .nil) := by
    change endpoint.owns (s.reg (port 0)) _
    rw [cur];exact descriptor_owns own
  obtain ⟨v,go,heap⟩ := endpoint.lift.sound (low s) child part.eq part.sep
  obtain ⟨t,run,eq,bank⟩ := embed_runs go
  have cap := (descriptor_size own).2
  exact ⟨t,run.mono (by rw [show endpoint.lift.rate = 23 from rfl];omega) le_rfl,
    (congrArg Store.heap eq).trans heap,bank⟩

theorem flushEnd_runs (cur : saved s pendingEq = .ptr d.addr) (own : isolated d .nil)
    (part : Split s.heap (descriptor d .nil) g) :
    ∃ t, flushEnd.Runs s t 73 s.size ∧ t.heap = g ∧ saved t pendingEq = .nil ∧
      ∀ i, i ≠ pendingEq → saved t i = saved s i := by
  let v := s.put (port 0) (saved s pendingEq)
  have ptr : v.reg (port 0) = .ptr d.addr := by simp [v,Store.put,cur]
  obtain ⟨u,del,eq,bank⟩ := releaseEnd_runs ptr own part
  have go := Routine.seq_runs (port 27) (rCopy_runs s (slot pendingEq) (port 0))
    (Routine.seq_runs (port 27) del (rClear_runs u (slot pendingEq)))
  refine ⟨_,go.mono le_rfl (max_le le_rfl (max_le le_rfl del.output_size)),eq,
    Function.update_self ..,?_⟩
  intro i ne
  exact (Function.update_of_ne (slots_ne (fun e => ne (Fin.ext e))) ..).trans
    ((congrFun bank i).trans (Function.update_of_ne (apart i 0) ..))

/-- Physical header for a right equality with a temporary left cut. -/
def rightHalf (i : ℕ) (cut hi : BoundRec) (next : Word) : TieBookWrapper.Row :=
  ![.nil,next,.ptr cut.addr,.ptr hi.addr,.nil,.nil,.nil,.ptr cut.addr,.ptr i,.nil]

theorem saveEnd_runs {i : ℕ} {hi : BoundRec}
    (cur : saved s (arg 3) = .ptr i) (fresh : i ∉ h)
    (eq : s.heap = h.insert i (rightHalf i d hi w)) :
    ∃ t, (saveEnd.toRoutine (port 27)).Runs s t 11 s.size ∧ t.heap = h ∧
      t.reg (port 0) = .ptr d.addr ∧ saved t pendingEq = .ptr hi.addr ∧
      saved t (arg 3) = w ∧ ∀ j, j ≠ arg 3 → j ≠ pendingEq → saved t j = saved s j := by
  let v := ((s.put (slot pendingEq) .nil).put (port 1) (.ptr i)).put (slot pendingEq) (.ptr hi.addr)
  let t : State := ⟨((v.put (port 0) (.ptr d.addr)).put (slot (arg 3)) w).reg,h⟩
  rw [reg_saved] at cur
  have ev : saveEnd.exec s = some t := by
    simp +decide [saveEnd,Step.seqList,Step.exec,Store.put,cur,eq,rightHalf,slots_ne (by decide : (arg 3).val ≠ (arg 7).val),
      rows_erase_insert_of_notMem fresh,t,v,pendingEq]
  refine ⟨t,(Step.sound _ _ ev).1,rfl,?_,?_,Function.update_self ..,?_⟩
  · simp +decide [t,Store.put]
  · simp +decide [t,v,reg_saved,Store.put,pendingEq,slots_ne (by decide : (arg 7).val ≠ (arg 3).val)]
  intro j a b
  simp only [reg_saved,t,v,Store.put,Function.update_of_ne (apart _ _),
    Function.update_of_ne (slots_ne (fun e => a (Fin.ext e))),
    Function.update_of_ne (slots_ne (fun e => b (Fin.ext e)))]

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
