module

public import DCH.Merger.Machine.ReplaceSymbolicStagePorts
import Mathlib.Tactic

/-! Stage the accepted searches before changing any public predecessor. The second pass takes only the tagged store and a queue of eight-word packets. It returns those same cells as a linked list of answers. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
open PointerMachine FingerTree.Code SourceSplice BridgeCode Overlay
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference
open BridgeCode.RequestHeap (World)
open FiniteQueue (Ticket)
open scoped Classical

variable {I Y : Inputs} {p : Point} {W : World} {C : RepairBatch.Context} {e : ExecutedSearch}
  {a : Args} {v : BridgeCode.Mem} {h k t : Storage}


namespace Native

/-- Allocate, store eight arguments, clear the successor, test for an empty
queue, set the previous link or the head, and advance the tail. -/
def enqueueCost : ℕ := 1+8+1+1+1+1

/-- Test the cursor, read eight arguments and its successor, overwrite the
two result fields, then advance. The successor remains in the ninth field. -/
def consumeCost : ℕ := 1+8+1+2+1

def Checked (input : Mem) (code : Code) (b : Bool) :=
  ∃r,code.exec input=some ⟨r,input.heap⟩ ∧ (r 18≠.nil ↔ b=true)

theorem checked_iff {input : Mem} {code : Code} {b : Bool} (safe : readOnly code) :
    Checked input code b ↔ Tested input code b := by
  constructor
  · rintro ⟨r,test,flag⟩
    exact ⟨_,test,flag⟩
  · rintro ⟨u,test,flag⟩
    exact ⟨u.reg,by rw [←readOnly.heap safe test]; exact test,flag⟩

/-- The list is the queue in FIFO order. The two base ticks clear the head
and tail. The first clock is the cost of the native control and routing
scripts. The second includes the dispatches and packet allocations. -/
inductive Gather (v : Mem) : Cursor → List SavedPorts → ℕ → ℕ → Prop where
  | done : Gather v stop [] 0 2
  | skip {c c' : Cursor} {input : Mem} {code : Code} {ps : List SavedPorts} {i n q : ℕ}
      (next : Next v c input code c' i)
      (test : Checked input (gate c) false)
      (tail : Gather v c' ps n q) :
      Gather v c ps (charge c code false i+n) (4+q)
  | search {c c' : Cursor} {input : Mem} {code : Code} {ps : List SavedPorts}
      {regs : Reg → Word} {i n q : ℕ}
      (next : Next v c input code c' i)
      (test : Checked input (gate c) true)
      (run : code.exec input=some ⟨regs,input.heap⟩)
      (tail : Gather v c' ps n q) :
      Gather v c (save regs::ps) (charge c code true i+n) (4+enqueueCost+q)

/-- The terminal ticks check for the empty suffix and return the list head.
There is no parameter for a saved native heap or a source of search addresses. -/
inductive Drain : Heap → List SavedPorts → Heap → List (ℕ × ℕ) → ℕ → Prop where
  | done {m : Heap} : Drain m [] m [] 2
  | search {m z : Heap} {ps : List SavedPorts} {p : SavedPorts}
      {res : ℕ × ℕ} {out : List (ℕ × ℕ)} {j t : ℕ}
      (one : Find m (restore p) res t)
      (tail : Drain (attach m res).ret ps z out j) :
      Drain m (p::ps) z (res::out) (consumeCost+t+(attach m res).time+j)

variable {c : Cursor} {m z : Heap} {out : List (ℕ × ℕ)} {n k i j : ℕ} {ps : List SavedPorts}

theorem Drain.length (run : Drain m ps z out j) : ps.length=out.length := by
  induction run with
  | done => rfl
  | search _ _ ih => exact congrArg Nat.succ ih

/-- The previous charge used sixteen ticks to transfer the arguments. The
queue uses twenty-six, plus two ticks once for the whole replacement. -/
def Staged (v : Mem) (c : Cursor) (m z : Heap) (out : List (ℕ × ℕ)) (n k : ℕ) :=
  ∃ps i j,Gather v c ps n i ∧ Drain m ps z out j ∧ i+j=k+2+10*out.length

theorem Automatic.stage (exec : Automatic v c m z out n k) : Staged v c m z out n k := by
  induction exec with
  | done => exact ⟨_,_,_,.done,.done,rfl⟩
  | skip next test _ ih =>
    obtain ⟨_,_,_,first,last,fee⟩ := ih
    exact ⟨_,_,_,.skip next ((checked_iff next.readOnly.2.1).mpr test) first,last,by omega⟩
  | @search _ _ input ports _ _ _ _ _ _ _ _ _ next test run hit _ ih =>
    obtain ⟨_,_,_,first,last,fee⟩ := ih
    have raw := run
    have raw' : ports.heap=input.heap := readOnly.heap next.readOnly.2.2 run
    have shape : ports=(⟨ports.reg,input.heap⟩ : Mem) := by rw [←raw']
    rw [shape] at raw
    refine ⟨_,_,_,.search next ((checked_iff next.readOnly.2.1).mpr test) raw first,
      .search (save_find.mpr hit) last,?_⟩
    simp only [List.length_cons,enqueueCost,consumeCost]
    omega

theorem Gather.toAutomatic (g : Gather v c ps n i) (d : Drain m ps z out j) :
    ∃k,Automatic v c m z out n k ∧ i+j=k+2+10*out.length := by
  induction g generalizing m z out j with
  | done => cases d;exact ⟨_,.done,rfl⟩
  | skip step test _ ih =>
    obtain ⟨_,trace,fee⟩ := ih d
    exact ⟨_,.skip step ((checked_iff step.readOnly.2.1).mp test) trace,by omega⟩
  | search step test run _ ih =>
    cases d with
    | search hit tail =>
      obtain ⟨_,trace,fee⟩ := ih tail
      refine ⟨_,.search step ((checked_iff step.readOnly.2.1).mp test) run (save_find.mp hit) trace,?_⟩
      simp only [List.length_cons,enqueueCost,consumeCost]
      omega

theorem Staged.automatic (exec : Staged v c m z out n k) : Automatic v c m z out n k := by
  obtain ⟨_,_,_,g,d,paid⟩ := exec
  obtain ⟨t,run,fee⟩ := g.toAutomatic d
  have eq : k=t := by omega
  exact eq.symm ▸ run

theorem Staged.bound (exec : Staged v c m z out n k) :
    n+k+2+10*out.length ≤ n+2*k ∧ out.length ≤ k := by
  have small : 2+10*out.length≤k := by
    have run := exec.automatic
    clear exec
    induction run with
    | done => exact le_rfl
    | skip => omega
    | search => rw [List.length_cons];omega
  omega

end Native

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
