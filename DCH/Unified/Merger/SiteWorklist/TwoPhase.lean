module

public import DCH.Unified.Merger.SiteWorklist.Reachable
public import DCH.Unified.Merger.SiteWorklist.Simple
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

open Active Stage

def twoPhaseWorklistRoutine : Driver :=
  chain (refineWorklistRoutine.bank 2) (chain transfer (refineWorklistRoutine.bank 2))

def phaseSpace := C_wl_sp+(physSplitter.C+1+C_wl_sp)

variable {S T : Finset Point} {H K : Finset Shortcut} {read : Decoder S T H}
    {rev : Decoder T S K} {ow rw : Word → Bool} {general simple : Invariant}
    {s : Memory} {base g : Rows 10} {v : Word} {xs packets : List Site}

/-- The input packet list supplies the candidate trees, one per fused
streak. The bounds are obtained by scanning the actual first archive. -/
theorem twoPhaseWorklistRoutine_runs
    (first : Discipline read ow general) (second : Discipline rev rw simple)
    (trees : WorklistRep base v packets g)
    (pending : WorklistRep g ((view s).reg 32) xs s.heap)
    (ok : ∀ x ∈ xs, general g x)
    (polarity : ∀ x ∈ xs, x.cell.polarity = false)
    (fragments : ∀ f a m, History read g xs f a m →
      packets.length = (Harvest.fused f a).length)
    (valid : ∀ f a m, History read g xs f a m → ∀ jobs,
      Packet.Attached packets (Harvest.fused f a) jobs →
      ∀ h w front k, List.Forall₂ Harvest.Rel (Harvest.solids a) front →
        Harvest.Contacts base h a → WorklistRep h w front k →
        ∀ y ∈ jobs, simple k y) :
    ∃ (t : Memory) (w : Word) (f h k : Rows 10) (a front jobs b : List Site)
        (m n work : ℕ),
      twoPhaseWorklistRoutine.Runs (s.extend ![.nil,v]) (t.extend ![w,v])
        work (s.size+phaseSpace*(2+mass xs+mass packets)) ∧
      History read g xs f a m ∧ List.Forall₂ Harvest.Rel (Harvest.solids a) front ∧
      Harvest.Contacts base h a ∧ Harvest.Contacts base h (front++b.reverse) ∧
      WorklistRep h w front k ∧
      Packet.Attached packets (Harvest.fused f a) jobs ∧
      (∀ y ∈ jobs, y.cell.polarity = true) ∧
      History rev k jobs.reverse k b n ∧ Simple (rev k) k jobs.reverse b ∧
      (∀ y ∈ b, y.cell.polarity = true) ∧ WorklistRep k ((view t).reg 34) b.reverse t.heap ∧
      (∃ steps counted scans, Tally read ow g xs f a m steps counted scans) ∧
      (∃ steps counted scans, Tally rev rw k jobs.reverse k b n steps counted scans) ∧
      work+rate*(reserve front+reserve b) ≤ rate*(reserve xs+reserve packets) +
        m+n+transferFee a.length packets.length+12 := by
  obtain ⟨u,f,a,i,m,go,_,out,tr,meter,paid⟩ := refineWorklistRoutine_runs first pending ok
  obtain ⟨h,inc,available⟩ := Harvest.retain tr trees
  have usable := tr.usable polarity
  have len := fragments f a m tr
  obtain ⟨y,w,k,front,jobs,move,rel,ar,attached,stack⟩ :=
    transfer_runs (s:=u) available out usable len
  have good := valid f a m tr jobs attached h w front k rel inc ar
  have keep := Harvest.saved out (fun x hx => usable x (List.mem_reverse.mp hx))
  have saved : reserve a = reserve front := by
    have rev : reserve (Harvest.solids a) = reserve a := by
      simpa [Harvest.solids,List.filter_reverse,reserve] using keep
    exact rev.symm.trans (Harvest.conserved rel)
  rw [saved] at paid
  obtain ⟨t,z,b,j,n,run,_,last,history,charges,fee⟩ :=
    refineWorklistRoutine_runs second stack (fun y hy => good y (List.mem_reverse.mp hy))
  obtain ⟨sz,rs,pol⟩ := attached.metrics
  obtain ⟨rfl,simpleRun,live⟩ := history.simple pol
  rw [sz] at run
  rw [rs] at fee
  have prog := Routine.seq_runs (localReg 33) (Routine.bank_runs _ ![.nil,v] go)
    (Routine.seq_runs (localReg 33) move (Routine.bank_runs _ ![w,v] run))
  have su := go.output_size
  have sy : y.size ≤ u.size+a.length := move.output_size
  have bound := emitted_bound pending tr out go.output_size
  refine ⟨t,w,f,h,_,a,front,jobs,b,m,n,_,prog.mono le_rfl ?_,tr,rel,inc,
    reachable inc available rel ar attached simpleRun,ar,
    attached,
    fun y hy => pol y (List.mem_reverse.mpr hy),history,simpleRun,live,last,meter,charges,?_⟩
  · rw [show 2+mass xs+mass packets = 1+mass xs+(1+mass packets) by omega,
      Nat.mul_add phaseSpace (1+mass xs),phaseSpace,Nat.add_mul C_wl_sp,Nat.add_mul C_wl_sp]
    omega
  rw [Nat.mul_add,Nat.mul_add];omega

end DCH.Unified.Merger.SiteWorklist
