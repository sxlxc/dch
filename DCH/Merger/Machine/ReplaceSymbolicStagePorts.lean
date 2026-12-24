module

public import DCH.Merger.Machine.ReplaceSymbolicAutomatic
import Mathlib.Tactic

/-! A read-only pass over the ticket chain, ray directory and gap. All state needed to resume one tagged walk fits in eight words. The ninth field of the staging row is its successor. -/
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

/-- A syntactic check covers both arms of each guard, including skipped requests. -/
def readOnly : Code → Bool
  | .skip => true
  | .atom (.write ..) => false
  | .atom _ => true
  | .seq a b | .branch _ a b => readOnly a && readOnly b

theorem readOnly.heap {code : Code} {x y : Mem}
    (safe : readOnly code) (run : code.exec x=some y) : y.heap=x.heap := by
  induction code generalizing x y with
  | skip => cases Option.some.inj run; rfl
  | atom a =>
    cases a with
    | assignment a => exact Assignment.eval_heap run
    | read b f d =>
      cases at_ : x.reg b <;> simp [Script.exec,Atom.exec,at_] at run
      rename_i i
      cases lk : x.heap.lookup i <;> simp [lk] at run
      subst y
      rfl
    | write => cases safe
  | seq a b ia ib =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨u,ax,by_⟩ := Option.bind_eq_some_iff.mp run
    exact (ib last by_).trans (ia first ax)
  | branch test a b ia ib =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨choice,_,path⟩ := Option.bind_eq_some_iff.mp run
    cases choice
    · exact ib right path
    · exact ia left path

private theorem ray_readOnly (i : Ray) : readOnly (rayGate i) ∧ readOnly (rayCode i) := by
  obtain ⟨g,side⟩ := i
  cases g <;> cases side <;> decide

theorem Next.readOnly {c c' : Cursor} {input : Mem} {code : Code} {n : ℕ}
    (step : Next v c input code c' n) :
    input.heap=v.heap ∧ readOnly (gate c) ∧ readOnly code := by
  cases step with
  | finite => exact ⟨rfl,show Native.readOnly CrossingRoute.gate from by decide,by decide⟩
  | @ray i _ => exact ⟨rfl,ray_readOnly i⟩
  | gap => exact ⟨rfl,by decide,by decide⟩

/-- The shell pointers, two source headers and four shortcut heads. -/
abbrev SavedPorts := Fin 8 → Word

def save (regs : Reg → Word) : SavedPorts :=
  ![regs 0,regs 1,regs 16,regs 17,regs 24,regs 25,regs 26,regs 27]

def restore (row : SavedPorts) (i : Reg) : Word :=
  match i.val with
  | 0 => row 0
  | 1 => row 1
  | 16 => row 2
  | 17 => row 3
  | 24 => row 4
  | 25 => row 5
  | 26 => row 6
  | 27 => row 7
  | _ => .nil

theorem save_entry (m : Heap) (regs : Reg → Word) :
    entry m (restore (save regs))=entry m regs := rfl

theorem save_find {m : Heap} {regs : Reg → Word} {out : ℕ × ℕ} {t : ℕ} :
    Find m (restore (save regs)) out t ↔ Find m regs out t := by
  constructor <;> intro run <;> cases run with
  | done trace => exact .done trace

/-- One packet is a single ordinary nine-word row. -/
def packet (ports : SavedPorts) (link : Word) (f : Fin 9) : Word :=
  if h : f.val<8 then ports ⟨f.val,h⟩ else link

def unpacket (row : Fin 9 → Word) (i : Fin 8) : Word := row i.castSucc

theorem read_packet (ports : SavedPorts) (link : Word) :
    unpacket (packet ports link)=ports ∧ packet ports link 8=link := by
  refine ⟨?_,rfl⟩
  funext i
  exact dite_eq_left i.isLt

/-- Reuse the just-consumed packet as the output pair without changing the link. -/
def answer (row : Fin 9 → Word) (out : ℕ × ℕ) :=
  Function.update (Function.update row 0 (.ptr out.1)) 1 (.ptr out.2)

theorem answer_fields (row : Fin 9 → Word) (out : ℕ × ℕ) :
    answer row out 0=.ptr out.1 ∧ answer row out 1=.ptr out.2 ∧ answer row out 8=row 8 := by
  simp [answer]

end Native

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
