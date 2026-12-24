module

public import DCH.Merger.Machine.CertificateRepairQueues
public import DCH.Machine.RecordCall

/-! Execute the certificate extractor and the reverse-index edits in
the same widened record store. The extractor has no allocation
instructions, hence every appended index link survives its whole run. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CertificateDifference
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice Overlay EventIndex CertificateEventDelta
open scoped Classical

private def keepsIndex {α β γ : Type} : Instruction α β γ → Bool
  | .alloc .. => false
  | _ => true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem both_keeps : ∀ i, keepsIndex (both.code i)=true := by decide

set_option backward.isDefEq.respectTransparency false in
private theorem preserves {P : Routine R F} (ok : ∀ i, keepsIndex (P.code i)=true)
    (e : RecordFields.Extra K) {s t : P.machine.State} {k p} (walk : Trace P.machine s t k p) :
    Trace (RecordFields.machine P.machine K) (RecordFields.state e s) (RecordFields.state e t) k p := by
  induction walk with
  | refl s => simpa [RecordFields.state] using Trace.refl (RecordFields.state e s)
  | @step s t u k p act _ ih =>
    have fixed : RecordFields.stepExtra s e=e := by
      cases op : P.code s.pc <;> simp [RecordFields.stepExtra,Routine.machine,op]
      have := ok s.pc; simp [op,keepsIndex] at this
    have act' := RecordFields.step e act
    rw [fixed] at act'
    have total := Trace.step act' ih
    have keys : (RecordFields.state e s).heap.keys=s.heap.keys := RecordFields.keys e s.heap
    rwa [keys] at total
  | weaken _ hk hp ih => exact ih.weaken hk hp

def wideBoth : Routine R 10 := RecordFields.routine both 1
def wide (s : Mem) (idx : Index) : WideMem := RecordFields.store (fun a (_ : Fin 1) => idx a) s

theorem wide_run {s t : Mem} {k p} (run : both.Runs s t k p) (idx : Index) :
    wideBoth.Runs (wide s idx) (wide t idx) k p := by
  obtain ⟨last,halt,trace⟩ := run
  exact ⟨last,by simp [wideBoth,RecordFields.routine,halt,RecordFields.fields],
    preserves both_keeps (fun a (_ : Fin 1) => idx a) trace⟩

/-- Extract the two queues and retire every lost finite row directly
from the surviving event index, keeping the new queue for partner repair. -/
def retireChanges : Routine R 10 := .seq 5 wideBoth
  (.seq 5 ((assign (.copy 42 36) : WideCode).code 5) (dropRows false 4))

private theorem table_copy {h h' idx owners rows} (rep : Represents h idx owners rows) (same : h'.keys=h.keys) :
    Represents h' idx owners rows :=
  ⟨fun a m => same ▸ rep.roots a m,fun a m i hit => ⟨same ▸ (rep.issued a m i hit).1,(rep.issued a m i hit).2⟩,
    rep.unique,rep.lists⟩

theorem changed_nodup (xs ys : List Row) (nd : (addresses xs).Nodup) : (addresses (changed xs ys)).Nodup := by
  simpa [addresses,changed] using (((sublist_minus (uniqueRows xs) ys).trans (unique_sublist xs)).map Prod.fst).nodup nd

/-- All old destination handles are read from the resident event rows.
The input index may have been produced by an earlier replacement. -/
theorem retire_changes {s t : Mem} {S xs ys lost fresh} (queues : Queues s t S xs ys lost fresh)
    (nd : (addresses xs).Nodup)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    {idx owners rows} (rep : Represents s.heap idx owners rows) (capacity : ∀ a∈owners, (rows a).card≤6)
    (dest : Tagged→ℕ) (resident : ∀ x∈changed xs ys, dest (atColumn S x.2)∈owners ∧ x.1∈rows (dest (atColumn S x.2)) ∧
      read s.heap x.1 (rightField false)=some (.ptr (dest (atColumn S x.2)))) :
    let erased := memberAddresses dest (labelled S (changed xs ys))
    ∃ (u : WideMem) (out : Index), retireChanges.Runs (wide s idx) u (90*(xs.length+ys.length)+37*lost.card+30) s.size ∧
      u.heap=place t.heap out ∧ Represents t.heap out owners (deleted rows erased) ∧
      u.reg 20=nextAt (addresses (changed ys xs)) .nil ∧ Links t.heap 4 (addresses (changed ys xs)) .nil ∧
      u.reg 5=.nil ∧ u.reg 19=.scalar 0 ∧ u.reg 0=s.reg 0 ∧ u.reg 3=s.reg 3 := by
  let w := wide t idx
  let v := w.put 36 (w.reg 42)
  let erased := memberAddresses dest (labelled S (changed xs ys))
  have move : (assign (.copy 42 36) : WideCode).exec w=some v := rfl
  have ids : erased.map Prod.fst=addresses (changed xs ys) := by simp [erased,addresses,memberAddresses,labelled,List.map_map,Function.comp_def]
  have count : erased.length=lost.card := by
    rw [←queues.lostLabels,List.toFinset_card_of_nodup queues.lostOnce];simp [erased,memberAddresses]
  have work : ∀ q∈erased, q.2∈owners ∧ q.1∈rows q.2 ∧ read t.heap q.1 (rightField false)=some (.ptr q.2) := by
    intro q hq
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp hq
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,i,port⟩ := resident x mem
    exact ⟨a,i,(queues.frame _ _ (by decide)).trans port⟩
  obtain ⟨u,out,run,heap,valid,regs⟩ := retire_worklist false 4 erased v idx rfl (table_copy rep queues.keys)
    capacity work (ids ▸ changed_nodup xs ys nd) (ids ▸ queues.lostLinks)
    (by simpa [ids,v,w,wide,RecordFields.store,Store.put] using queues.lostHead)
    (queues.nil_.trans nil_) (queues.zero.trans zero)
  have action := Routine.seq_runs 5 (wide_run queues.run idx) (Routine.seq_runs 5 (Script.sound _ 5 move).1 run)
  have size : w.size=s.size := by simp [w,wide,RecordFields.store,Store.size,queues.keys]
  refine ⟨u,out,action.mono ?_ ?_,heap,valid,(regs 20 (by decide) (by decide) (by decide) (by decide)).trans queues.newHead,
    queues.newLinks,(regs 5 (by decide) (by decide) (by decide) (by decide)).trans (queues.nil_.trans nil_),
    (regs 19 (by decide) (by decide) (by decide) (by decide)).trans (queues.zero.trans zero),
    (regs 0 (by decide) (by decide) (by decide) (by decide)).trans queues.pivot,
    (regs 3 (by decide) (by decide) (by decide) (by decide)).trans queues.successor⟩
  · change 90*(xs.length+ys.length)+23+1+(1+1+(37*erased.length+4))≤_
    omega
  · change max s.size (max w.size w.size)≤s.size; simp [size]

end DCH.Merger.Physical.BridgeCode.CertificateDifference
