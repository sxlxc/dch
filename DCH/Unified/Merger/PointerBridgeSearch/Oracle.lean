module

public import DCH.Unified.Merger.PointerBridgeSearch.Dispatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PointerBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch
open PerturbCmp (activePool decidePred polyCmpX predClock)
open scoped Classical

open DCH.Unified.JoinDelete CertRefine MergerInit.Machine

open MergerBands.Banks (right store left_reg right_reg
  put_right put_left right_runs)

abbrev PtrRegs := 16 + K + DirRegs
abbrev Program10 := Routine PtrRegs 10
abbrev Aux := Fin DirRegs → Word
def port (r : R) := Fin.castAdd DirRegs (low r)
def rU := port 0
def rV := port 1
def rZ := port 2
def rOut := port 3
def rULo := port 4
def rUHi := port 5
def rVLo := port 6
def rVHi := port 7
def aux := right (16+K) DirRegs

def packed (s : Mem) (e : Extra) (g : Aux) := (s.extend e).extend g

@[simp] theorem packed_port (s : Mem) (e : Extra) (g : Aux) (r : R) :
    (packed s e g).reg (port r) = s.reg r :=
  (left_reg ..).trans (read_low ..)

/-- The two private banks may start with arbitrary contents. -/
structure Exec (p : Program10) (s t : Mem) (k : ℕ) : Prop where
  heap : t.heap = s.heap
  runs : ∀ (e : Extra) (g : Aux), ∃ f h, p.Runs (packed s e g) (packed t f h) k s.size

variable {s t u : Mem} {k l : ℕ} {p q : Program10}

theorem Exec.ofRun {a : Code} (go : Run a s t k s.size) (heap : t.heap = s.heap) :
    Exec (a.bank DirRegs) s t k := by
  refine ⟨heap,fun e g => ?_⟩
  obtain ⟨f,h⟩ := go e
  exact ⟨f,g,a.bank_runs g h⟩

theorem Exec.size (x : Exec p s t k) : t.size = s.size :=
  congrArg (fun h => h.keys.card) x.heap

theorem Exec.then (x : Exec p s t k) (y : Exec q t u l) :
    Exec (.seq (port 8) p q) s u (k+1+l) := by
  refine ⟨y.heap.trans x.heap,fun e g => ?_⟩
  obtain ⟨f,h,a⟩ := x.runs e g
  obtain ⟨v,w,b⟩ := y.runs f h
  rw [x.size] at b
  exact ⟨v,w,by simpa only [max_self] using Routine.seq_runs (port 8) a b⟩

def oracleCall : Program10 :=
  .seq (port 8) (rCopy rU (aux dirU))
    (.seq (port 8) (rCopy rV (aux dirV))
      (.seq (port 8) (rCopy rZ (aux dirZ))
        (.seq (port 8) (RegisterMap.program directionRoutine aux) (rCopy (aux dirOut) rOut))))

private theorem send (s : Mem) (e : Extra) (g : Aux) (i : R) (j : Fin DirRegs) :
    (rCopy (port i) (aux j)).Runs (packed s e g)
      (packed s e (Function.update g j (s.reg i))) 1 s.size := by
  have go := rCopy_runs (packed s e g) (port i) (aux j)
  rw [packed_port,show (packed s e g).put (aux j) (s.reg i) =
    packed s e (Function.update g j (s.reg i)) from put_right ..] at go
  exact go

private theorem receive (s : Mem) (e : Extra) (g : Aux) :
    (rCopy (aux dirOut) rOut).Runs (packed s e g)
      (packed (s.put 3 (g dirOut)) e g) 1 s.size := by
  have go := rCopy_runs (packed s e g) (aux dirOut) rOut
  rw [show (packed s e g).reg (aux dirOut) = g dirOut from right_reg ..] at go
  have eq : (packed s e g).put rOut (g dirOut) = packed (s.put 3 (g dirOut)) e g := by
    change (store (s.extend e).reg g s.heap).put (Fin.castAdd DirRegs (low 3)) _ = _
    rw [put_left]
    have h : (s.extend e).put (low 3) (g dirOut) = (s.put 3 (g dirOut)).extend e :=
      put_left ..
    exact congrArg (fun x => Store.extend x g) h
  rw [eq] at go
  exact go

def tested (s : Mem) (m : BridgeMove) := s.put 3 (.scalar (moveCode m))

theorem oracleCall_runs {a b az A B z jump st} (ok : StateOK s a b az A B z jump st)
    {gi gj : ℕ} (valid : st.Valid A.length B.length gi gj) :
    Exec oracleCall s (tested s (oracle A B z st)) (dirClock+8) := by
  refine ⟨rfl,fun e g => ?_⟩
  let g₁ := Function.update g dirU (s.reg 0)
  let g₂ := Function.update g₁ dirV (s.reg 1)
  let g₃ := Function.update g₂ dirZ (s.reg 2)
  have hu : g₃ dirU = .ptr (a st.left.atIndex) := by
    simpa [g₃,g₂,g₁,dirU,dirV,dirZ,dirReg,current] using ok.left.ptr
  have hv : g₃ dirV = .ptr (b st.right.atIndex) := by
    simpa [g₃,g₂,dirV,dirZ,dirReg,current] using ok.right.ptr
  have hz : g₃ dirZ = .ptr az := by simp [g₃,ok.sep]
  obtain ⟨v,run,heap,out,_⟩ := directionRoutine_runs ⟨g₃,s.heap⟩ _ _ _ _ _ _ hu hv hz
    (ok.rowsA.neighborsRow (valid.1.2.trans_le valid.2.2.1))
    (ok.rowsB.neighborsRow (valid.2.2.2.1.2.trans_le valid.2.2.2.2.2)) ok.rowsZ
  have call := right_runs (a:=(s.extend e).reg) run
  rw [heap] at call
  have back := receive s e v.reg
  rw [out] at back
  have all := Routine.seq_runs (port 8) (send s e g 0 dirU)
    (Routine.seq_runs (port 8) (send s e g₁ 1 dirV)
      (Routine.seq_runs (port 8) (send s e g₂ 2 dirZ)
        (Routine.seq_runs (port 8) call back)))
  refine ⟨e,v.reg,all.mono (by omega) ?_⟩
  change max s.size (max s.size (max s.size (max s.size s.size))) ≤ s.size
  simp

theorem after_test {a b az A B z jump st} (ok : StateOK s a b az A B z jump st)
    (c : Constants s) (m : BridgeMove) :
    StateOK (tested s m) a b az A B z jump st ∧ Constants (tested s m) ∧
    (tested s m).reg 3 = .scalar (moveCode m) := by
  have save (r : R) (ne : r ≠ 3) : (tested s m).reg r = s.reg r := by
    simp [tested,Store.put,ne]
  refine ⟨⟨⟨(save _ (by decide)).trans ok.left.ptr,fun d =>
    (save _ (by cases d <;> decide)).trans (ok.left.limits d)⟩,
    ⟨(save _ (by decide)).trans ok.right.ptr,fun d =>
    (save _ (by cases d <;> decide)).trans (ok.right.limits d)⟩,
    (save _ (by decide)).trans ok.sep,ok.rowsA,ok.rowsB,ok.rowsZ⟩,
    ⟨(save _ (by decide)).trans c.lt,(save _ (by decide)).trans c.nil,
    (save _ (by decide)).trans c.zero,(save _ (by decide)).trans c.one,
    (save _ (by decide)).trans c.two,(save _ (by decide)).trans c.three⟩,?_⟩
  simp [tested,Store.put]

end DCH.Unified.Merger.PointerBridgeSearch
end
