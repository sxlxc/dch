module
public import DCH.Unified.Merger.DisjointCoreBack.Stages
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open GuardWindow Queue DisjointCoreFront

def pipeline (flip : Bool) := Banks.join joinSites (spliceHullAndEmitRoutine flip) (Banks.right _ 16 8)
abbrev Total := StageWidth + 32
def R_back := R_core + Total
theorem width : R_core ≤ R_back := Nat.le_add_right ..
theorem room : 10 ≤ R_back := hregs.trans width

def src (i : Fin 16) := Banks.right StageWidth 32 (Banks.right 16 16 i)
def resultPort (i : Fin 16) := Banks.right R_core Total (src i)
def zero : Fin R_back := ⟨0,by have := room;omega⟩
def rootPort : Fin R_back := ⟨9,by have := room;omega⟩

def backCoreRoutine (flip : Bool) : Routine R_back 10 :=
  .seq zero (RegisterMap.program (pipeline flip) (Banks.right R_core Total))
    (.seq zero (rCopy (resultPort 0) zero) (rCopy (resultPort 9) rootPort))

def Plan.machine (p : Plan) := Banks.store p.args.reg (hullArgs p.hull p.jobs) p.start.heap
def Plan.input (p : Plan) (regs : Fin R_core → Word) : Store R_back 10 :=
  Banks.store regs p.machine.reg p.start.heap
def Plan.work (p : Plan) (rs : List SearchResult) (n : ℕ) :=
  p.clock rs+1+(173*p.count+51)+1+(22*p.jobs.length+39*n+29)+4

variable {p : Plan} {flip : Bool} {v : TieBookWrapper.Data} {ps : List Point} {f : Heap}

private theorem copies {n : ℕ} (s : Store n 10) {a b c d : Fin n}
    (ne : b ≠ a) (diff : d ≠ a) :
    let y := s.put a (s.reg c)
    let t := y.put b (y.reg d)
    t.reg a = s.reg c ∧ t.reg b = s.reg d := by
  simp [Store.put,Ne.symm ne,diff]

theorem port_runs {s : Store Total 10} {n peak : ℕ} (regs : Fin R_core → Word)
    (a : (pipeline flip).Runs p.machine s n peak) :
    ∃ t, (backCoreRoutine flip).Runs (p.input regs) t (n+4) peak ∧ t.heap = s.heap ∧
      t.reg zero = s.reg (src 0) ∧ t.reg rootPort = s.reg (src 9) := by
  let u := Banks.store regs s.reg s.heap
  let y := u.put zero (u.reg (resultPort 0))
  have copy := rCopy_runs u (resultPort 0) zero
  have last := rCopy_runs y (resultPort 9) rootPort
  have go := Banks.right_runs (a:=regs) a
  have su : u.size ≤ peak := a.output_size
  have sy : y.size ≤ peak := su
  have ne : rootPort ≠ zero := fun e => by have := congrArg Fin.val e;change 9 = 0 at this;omega
  have diff : resultPort 9 ≠ zero := by
    intro e
    have h := congrArg Fin.val e
    change R_core + (src 9).val = 0 at h
    have := hregs;omega
  refine ⟨_,(Routine.seq_runs zero go (Routine.seq_runs zero copy last)).mono
    (by omega) (max_le le_rfl (max_le su sy)),rfl,?_,?_⟩
  · exact (copies u (c:=resultPort 0) ne diff).1.trans (Banks.right_reg regs s.reg s.heap (src 0))
  exact (copies u (c:=resultPort 0) ne diff).2.trans (Banks.right_reg regs s.reg s.heap (src 9))

def ReadyAt (p : Plan) (flip : Bool) (v : TieBookWrapper.Data) (ps : List Point)
    (H h f : Heap) := HullInput flip p.x (installed p.jumps p.jobs) p.hull p.jobs v ps H h f

theorem pipeline_runs (a : Stages p) (regs : Fin R_core → Word)
    (last : ∀ qs rs H, Joined p qs rs H → ∃ h, ReadyAt p flip v ps H h f) :
    ∃ t qs rs H h, (backCoreRoutine flip).Runs (p.input regs) t (p.work rs ps.length)
      (p.size+ps.length) ∧ t.reg rootPort = .ptr p.hull.root ∧
      Delivery flip v ps t.heap (p.hull.heap v ps h) f (t.reg zero) ∧
      Joined p qs rs H ∧ ReadyAt p flip v ps H h f := by
  obtain ⟨u,qs,rs,go,done⟩ := joinSites_runs a
  obtain ⟨h,ready⟩ := last _ _ _ done
  obtain ⟨y,run,root,out,_⟩ := spliceHullAndEmitRoutine_runs ready
  have sz : u.heap.keys.card ≤ p.size := go.output_size
  have joined := (Banks.runs (Banks.right _ 16 8) go run).mono le_rfl
    (max_le (Nat.le_add_right ..) (Nat.add_le_add_right sz _))
  obtain ⟨t,full,heap,ret,dir⟩ := port_runs (p:=p) (flip:=flip) regs joined
  rw [src,Banks.right_reg] at ret dir
  exact ⟨_,qs,rs,_,h,full,dir.trans root,by rw [heap,ret];exact out,done,ready⟩

end DCH.Unified.Merger.DisjointCoreBack
