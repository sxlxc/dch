module

public import DCH.Unified.Merger.SiteWorklist.Stage
public import DCH.Unified.Merger.SiteWorklist.Tiling
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

open Stage DCH.Merger Fusion

/-- The two parked registers hold the fragment and candidate-packet heads.
The forward archive stays parked while the reverse worklist runs. -/
def stagedWorklistRoutine : Driver :=
  chain (refineProtectedRoutine.bank 2) (chain runFusion
    (chain attach (refineProtectedRoutine.bank 2)))

def overhead (pieces packets : ℕ) := fuseFee pieces + attachFee packets + 13

variable {s : Memory} {base g h : Rows 10} {w v : Word} {xs packets : List Site}
    {S T : Finset Point} {H : Finset Shortcut} {bs : List (SiteBand S T H)}
    {forward backward : Site → Prop}

/-- Staged input with the reversed fragments already classified and one
candidate tree per maximal streak. The attached jobs are popped right
to left, with left-to-right subdivision within each individual job. -/
theorem stagedWorklistRoutine_runs (codec : Codec S T H)
    (trees : WorklistRep base v packets g)
    (spans : Link g w (bs.map codec.pack).reverse h)
    (pending : WorklistRep h ((view s).reg 32) xs s.heap)
    (len : packets.length = (SiteBand.fuse bs).length)
    (rules : Rules h forward) (ok : ∀ x ∈ xs, forward x)
    (second : ∀ k, Seed.Contains base k → Rules k backward)
    (valid : ∀ jobs, Packet.Attached packets ((SiteBand.fuse bs).map codec.pack) jobs →
      ∀ y ∈ jobs, backward y) :
    ∃ (t : Memory) (archive : Word) (k : Rows 10) (a b jobs : List Site) (m n work : ℕ),
      stagedWorklistRoutine.Runs (s.extend ![w,v]) (t.extend ![archive,v])
        work (s.size+protectedSpace*(2+mass xs+mass packets)) ∧
      WorklistRep base archive a.reverse k ∧
      WorklistRep k ((view t).reg 34) b.reverse t.heap ∧
      Refinement h xs a m ∧ Packet.Attached packets ((SiteBand.fuse bs).map codec.pack) jobs ∧
      Refinement k jobs.reverse b n ∧
      (∀ y ∈ a++b, y.cell.closed = true) ∧
      work + rate*(reserve a + reserve b) ≤ rate*(reserve xs + reserve packets) +
        m + n + overhead bs.length packets.length := by
  obtain ⟨u,a,i,m,go,_,out,tr,ca,pa⟩ := refineProtectedRoutine_runs rules pending ok
  obtain ⟨r,ar,link⟩ := spans.move out
  obtain ⟨k,archive,pool⟩ := trees.swap ar
  obtain ⟨y,fuse,empty,post⟩ := Stage.fusion_runs (s:=u) (v:=v) (bs:=bs) codec link
  obtain ⟨z,jobs,attachRun,batch,stack⟩ := Stage.attach_runs (s:=y) (w:=(view u).reg 34)
    pool post empty (by rw [List.length_map];exact len)
  obtain ⟨sz,rs,_⟩ := batch.metrics
  obtain ⟨t,b,j,n,finish,_,last,tr',cb,pb⟩ := refineProtectedRoutine_runs
    (second k archive.includes) stack (fun y hy => valid jobs batch y (List.mem_reverse.mp hy))
  rw [sz] at finish
  rw [rs] at pb
  have run := Routine.seq_runs (localReg 33) (Routine.bank_runs _ ![w,v] go)
    (Routine.seq_runs (localReg 33) fuse (Routine.seq_runs (localReg 33)
      attachRun (Routine.bank_runs _ ![(view u).reg 34,v] finish)))
  have su := go.output_size
  have sy : y.size ≤ u.size := fuse.output_size
  have sy' : z.size ≤ y.size := attachRun.output_size
  refine ⟨t,_,k,a,b,jobs,m,n,_,run.mono le_rfl ?_,archive,last,tr,batch,tr',
    fun y hy => (List.mem_append.mp hy).elim (ca y) (cb y),?_⟩
  · rw [show 2+mass xs+mass packets = 1+mass xs+(1+mass packets) by omega,
      Nat.mul_add protectedSpace (1+mass xs)]
    omega
  rw [Nat.mul_add,Nat.mul_add,overhead]
  omega

end DCH.Unified.Merger.SiteWorklist
