module
public import DCH.Unified.Merger.TwoPhaseEngine.MixedPayment
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Mixed
open Fusion

/-- Start with the stationary polarity, no pending half crossing, an empty
output stack and an empty retention stack. -/
def load (b : Bool) (y : State) (h : Heap) : State :=
  let u := (candidates b ⟨y.reg,h⟩).put (slot (cell 29)) .nil
  (u.put (slot (cell 33)) .nil).put (slot (cell 31)) .nil

def prepare (b : Bool) : Machine :=
  .seq (port 27) ((loadCandidates b).toRoutine (port 27)) (.seq (port 27)
    (rClear (slot (cell 29))) (.seq (port 27) (rClear (slot (cell 33))) (rClear (slot (cell 31)))))

def drain (b : Bool) : Machine :=
  .seq (port 27) (prepare b) Mixed.visit

theorem loaded (b : Bool) (y : State) (h : Heap) :
    let t := load b y h
    t.reg (port 0) = y.reg (port 1) ∧ saved t (arg 2) = .nil ∧ saved t (arg 3) = .nil ∧
    saved t (arg 1) = .scalar (Candidate.closedCode (!b)) ∧
    saved t (arg 4) = .scalar (Candidate.openCode (!b)) ∧ saved t (cell 31) = .nil ∧
    saved t (cell 29) = .nil ∧ saved t (cell 33) = .nil := by
  simp (disch := first | exact (apart _ _).symm | apply slots_ne; decide)
    [load,candidates,reg_saved,Store.put]

def program (b : Bool) : SweepCode :=
  .seq (Banks.right (R_win+R_tp) R_tp (port 27)) (orderedPatch b)
    ((RegisterMap.program (drain b) (Banks.right R_win R_tp)).bank R_tp)

def state (v : Opening.Mem) (y z : State) :=
  Banks.store (Banks.store v.reg y.reg y.heap).reg z.reg z.heap

structure Safe (s : State) (sites : List SiteData) (patch : Heap) (cap rays picks : ℕ) : Prop where
  valid : Consistent s sites cap rays picks
  separate : ∀ {t b}, Visit s sites t b → ∃ g, Split t.heap patch g

structure Drained (s : State) (sites : List SiteData) (t : State) (res : Phase.Queue)
    (rays picks : ℕ) : Prop where
  reach : Visit s sites t res
  empty : res.todo = []
  head : t.reg (port 0) = .nil
  flush : saved t (arg 2) = .nil
  zero : saved t (arg 9) = .nil
  tests : res.tested ≤ rays
  selected : res.picked ≤ picks

variable {s : SweepState} {v : Opening.Mem} {y z : State} {b : Bool}
  {k cap rays picks : ℕ} {sites : List SiteData} {o : Heap}

theorem program_runs (first : (orderedPatch b).Runs s (state v y z) k cap)
    (safe : Safe (load b y z.heap) sites o cap rays picks) :
    ∃ (t : State) (res : Phase.Queue) (g : Heap) (i : ℕ),
      (program b).Runs s (state v t ⟨z.reg,t.heap⟩) (k+23+i) cap ∧
      Drained (load b y z.heap) sites t res rays picks ∧ Split t.heap o g ∧
      Mixed.visit.Runs (load b y z.heap) t i cap ∧
      Ledger sites res i ∧
      i + archiveReserve res.done + extra_core * res.picked ≤
        archiveReserve sites + C_tp * (1 + sites.length + res.tested + res.picked) := by
  obtain ⟨t,res,i,ops,run,seen,empty,paid⟩ := loop safe.valid .base
  obtain ⟨ledger,bill⟩ := payment paid empty
  obtain ⟨_,tests,choices⟩ := safe.valid.cap seen
  have stopped : Visit (load b y z.heap) sites t ⟨[],res.done,res.tested,res.picked⟩ := by
    simpa only [←empty] using seen
  obtain ⟨head,flush⟩ := safe.valid.empty stopped
  obtain ⟨g,split⟩ := safe.separate seen
  have init : (prepare b).Runs ⟨y.reg,z.heap⟩ (load b y z.heap) 21 z.size := by
    let a := candidates b ⟨y.reg,z.heap⟩
    let d := a.put (slot (cell 29)) .nil
    let e := d.put (slot (cell 33)) .nil
    have tail := Routine.seq_runs (port 27) (rClear_runs d (slot (cell 33)))
      (rClear_runs e (slot (cell 31)))
    have all := Routine.seq_runs (port 27) (rClear_runs a (slot (cell 29))) tail
    exact (Routine.seq_runs (port 27) (loadCandidates_runs _ _) all).mono
      le_rfl (max_le le_rfl (max_le le_rfl (max_le le_rfl le_rfl)))
  have enter : (drain b).Runs ⟨y.reg,z.heap⟩ t (22+i) cap :=
    (Routine.seq_runs (port 27) init run).mono le_rfl
      (max_le first.output_size le_rfl)
  have step := Banks.right_runs (a:=v.reg) enter
  have go := Routine.seq_runs (Banks.right (R_win+R_tp) R_tp (port 27)) first
    ((RegisterMap.program (drain b) (Banks.right R_win R_tp)).bank_runs z.reg step)
  exact ⟨t,res,g,i,go.mono (by omega) (max_le le_rfl le_rfl),
    ⟨seen,empty,head,flush,seen.registers.zero safe.valid.zero,tests,choices⟩,split,run,ledger,bill⟩

end Mixed

def phaseOneRoutine (b : Bool) : SweepCode := releasePatchAfter (Mixed.program b)

end DCH.Unified.Merger.TwoPhaseEngine
