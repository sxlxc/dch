module

public import DCH.Unified.Merger.MergerInit.Tape
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace BandTape

def setup : Step 16 10 :=
  .seqList [.copy 7 10,.copy 7 0,.clear 1,.clear 4,.clear 8,.const 1 14]
def routine : CertRefine.Program := .seq 8 (setup.toRoutine 8) loop

theorem runs {s : Mem} {es : List Event} (tr : Machine.Trace s.heap (s.reg 7) es) :
    ∃ t, routine.Runs s t (21*es.length+13) (s.size+es.length) ∧
      Gaps.Out t s.heap s.heap (windows es) ∧ t.reg 9 = s.reg 9 ∧ t.reg 10 = s.reg 7 := by
  let u := (((((s.put 10 (s.reg 7)).put 0 (s.reg 7)).put 1 .nil).put 4 .nil).put 8 .nil).put 14 (.scalar 1)
  have init : (setup.toRoutine 8).Runs s u 11 s.size :=
    (Step.sound _ _ (by simp +decide [setup,Step.seqList,Step.exec,u,Store.put])).1
  have empty : Gaps.Out u s.heap s.heap [] := by
    refine ⟨fun _ _ => id,by simp +decide [u,Store.put],∅,[],by simp [u,Store.put],
      fun _ m _ => Finmap.notMem_empty m,by simp,by simp,rfl,?_,trivial⟩
    change u.reg 1 = .nil;simp +decide [u,Store.put]
  obtain ⟨t,run,out,save,head⟩ := loop_runs (hi:=none) tr empty (by simp +decide [u,Store.put])
    (by simp +decide [carry,u,Store.put]) (by simp [u,Store.put,Machine.value,DCH.Perturb.Sparse.Physical.encode])
  have sz : u.size = s.size := rfl
  exact ⟨t,(Routine.seq_runs 8 init run).mono (by omega) (by omega),by simpa using out,
    save.trans (by simp +decide [u,Store.put]),head.trans (by simp +decide [u,Store.put])⟩

end BandTape

abbrev State := Store (16+Machine.K) 10

/-- Forward band tape and backward gate chain. The two heaps are
independently disposable. Gate columns point to the persistent sources. -/
structure BandRows (s : State) (base : Rows 10) (es : List Event) : Prop where
  parts : ∃ h, Machine.Stack base h (s.reg (Machine.low 10)) es ∧
    Gaps.Out s.base h h (windows es)

def buildBandRecordsRoutine (side : Bool) : Machine.Code :=
  Machine.seq (scanGatesRoutine side) (Machine.lift BandTape.routine)

def bandRate := gateRate + 182

theorem buildBandRecordsRoutine_runs {d : Directory} {root : ℕ} {I : Inputs} {loc : LocatorTable}
    {base : Rows 10} (side : Bool) (s : State) (legal : I.Legal)
    (src : Sources d root I loc base) (inc : Seed.Contains base s.heap)
    (ptr : s.reg (Machine.low 9) = .ptr root) :
    let n := 1+I.left.length+I.right.length
    ∃ t, (buildBandRecordsRoutine side).Runs s t (bandRate*n) (s.size+16*n) ∧
      BandRows t s.heap (events I side) ∧ t.reg (Machine.low 9) = .ptr root ∧
      ∀ᶠ z in levels, let J := evaluated z I
        GateSpec z (J.side side) (J.side (!side)) (events I side) ∧
        List.Forall₂ (Span z) (windows (events I side)) (realBands (J.side side) (J.side (!side))) := by
  obtain ⟨u,go,stack,dir,good⟩ := scanGatesRoutine_from side s legal src inc ptr
  obtain ⟨v,run,rows,p,q⟩ := BandTape.runs (s:=u.base (R:=16) (K:=Machine.K)) stack.trace
  have next := BandTape.routine.bank_runs (u.extra (R:=16) (K:=Machine.K)) run
  rw [Store.extend_base] at next
  have len := events_length I side
  have size := go.output_size
  have sz : (u.base (R:=16) (K:=Machine.K)).size = u.size := rfl
  refine ⟨_,(Routine.seq_runs (Machine.low 8) go next).mono
    (by rw [bandRate,Nat.add_mul gateRate];omega) (by omega),⟨u.heap,?_,?_⟩,?_,
    good.mono (fun _ h => ⟨h,h.windows⟩)⟩
  · rw [Machine.read_low,q];exact stack
  · rw [Store.base_extend];exact rows
  rw [Machine.read_low,p];exact dir

def releaseBands : Machine.Code :=
  Machine.lift (.seq 8 (freeSpine 2 1 2 8) (freeSpine 9 10 2 8))

theorem releaseBands_runs {s : State} {base : Rows 10} {es : List Event}
    (a : BandRows s base es) :
    ∃ t, releaseBands.Runs s t (14*es.length+7) s.size ∧ t.heap = base ∧
      t.reg (Machine.low 9) = s.reg (Machine.low 9) := by
  obtain ⟨h,st,b⟩ := a.parts
  obtain ⟨g,ads,heap,sep,keys,nd,len,path,_⟩ := b.rows
  obtain ⟨u,first,hu,_,_,save⟩ := freeSpine_runs 2 1 2 8
    (by decide) (by decide) (by decide) heap sep keys nd path
  obtain ⟨k,ids,eq,dis,key,uniq,size,spine,_⟩ := st.rows
  have start : u.reg 10 = s.reg (Machine.low 10) := save 10 (by decide) (by decide) (by decide)
  obtain ⟨t,last,out,_,_,reg⟩ := freeSpine_runs 9 10 2 8 (by decide) (by decide) (by decide)
    (hu.trans eq) dis key uniq (by rw [start];exact spine)
  have go := (Routine.seq 8 (freeSpine 2 1 2 8) (freeSpine 9 10 2 8)).bank_runs
    (s.extra (R:=16) (K:=Machine.K)) (Routine.seq_runs 8 first last)
  rw [Store.extend_base] at go
  have width := windows_length es
  have sz : u.size ≤ s.size := first.output_size
  refine ⟨_,go.mono (by omega) (max_le le_rfl sz),out,?_⟩
  rw [Machine.read_low,reg 9 (by decide) (by decide) (by decide)]
  exact save 9 (by decide) (by decide) (by decide)
end DCH.Unified.Merger.MergerInit
