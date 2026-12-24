module
public import DCH.Unified.Merger.PhysMergerFinal.Classify
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out}
  {z : SiteData} {east wall : Bool} {frame : Heap} {q : Exact.Query} {v : State}

namespace Probe

def crossing (east : Bool) : Machine := .seq (port 27) (Fetch.load east) (Scan.test false)
def selected (east : Bool) : Machine := .seq (port 27) (loadWall east) (Scan.test true)
def classify (east : Bool) : Machine := kindSwitch east (crossing east) (selected east)

def allowance (price : Bool → ℕ) := switchFee + 22 + max (price false) (price true)
abbrev rate := allowance Scan.rate

theorem bound (price : Bool → ℕ) (wall : Bool) (n : ℕ) :
    switchFee + ((if wall then 9 else 21)+1 + price wall * (1+n)) ≤
      allowance price * (1+n) := by
  have le : price wall ≤ max (price false) (price true) := by cases wall;exact le_max_left ..;exact le_max_right ..
  unfold allowance
  rw [Nat.add_mul]
  have := Nat.mul_le_mul_right (1+n) le
  split <;> nlinarith

end Probe

theorem Enclosed.classify_runs (a : Enclosed w t) (mem : z ∈ stream false w.hist)
    (east : Bool) (args : ProbeArgs w t z v) :
    ∃ y, (Probe.classify east).Runs v y (Probe.rate * (1+xs.length)) v.size ∧
      y.heap = v.heap ∧ w.Decides z east (bankRegs y 14) := by
  obtain ⟨hp,head,key,copy,lo,hi,nil,pad⟩ := args
  obtain ⟨frame,sp,live,left,right,inc,cache⟩ := a.copied_frame
  obtain ⟨r,heap,keep,tree,kind,dispatch⟩ := a.switch_input mem east hp head
  rw [←keep] at head key copy lo hi nil
  rcases kind with kind|kind
  · obtain ⟨l,d,line,rows,geo⟩ := a.fixed_crossing mem east kind
    obtain ⟨m,call,eq,load,_⟩ := w.load_runs rows (heap.trans hp) head key copy lo hi nil
      (tree _ _ _ pad) left right inc cache
    have spec : w.Agrees z east false (w.query t l d line) := by
      filter_upwards [geo] with τ valid
      intro S V H end_ which
      cases end_ with
      | equality e => exact valid e which
      | selected c => exact (absurd (kind.symm.trans which.1) (by decide))
    obtain ⟨y,run,same,bit⟩ := Work.decide_runs mem load (by rw [eq,heap,hp];exact sp)
      live inc spec
    have go := (Routine.seq_runs (port 27) call run).mono le_rfl (max_le le_rfl call.output_size)
    have full := dispatch (Probe.crossing east) (Probe.selected east) y _
      (by rw [ite_eq_left kind];exact go)
    exact ⟨y,full.mono (Probe.bound Scan.rate false _) le_rfl,same.trans (eq.trans heap),bit⟩
  obtain ⟨rows,geo⟩ := a.fixed_wall mem east kind
  obtain ⟨m,call,eq,load,_⟩ := w.loadWall_runs rows (heap.trans hp) head lo hi nil
    (tree _ _ _ pad) left right inc
  have spec : w.Agrees z east true (Exact.point (if east then z.hi else z.lo).vertex) := geo
  obtain ⟨y,run,same,bit⟩ := Work.decide_runs mem load (by rw [eq,heap,hp];exact sp)
    live inc spec
  have go := (Routine.seq_runs (port 27) call run).mono le_rfl (max_le le_rfl call.output_size)
  have full := dispatch (Probe.crossing east) (Probe.selected east) y _
    (by rw [ite_eq_right (by rw [kind];decide)];exact go)
  exact ⟨y,full.mono (Probe.bound Scan.rate true _) le_rfl,same.trans (eq.trans heap),bit⟩

end DCH.Unified.Merger.PhysMergerFinal.Start
