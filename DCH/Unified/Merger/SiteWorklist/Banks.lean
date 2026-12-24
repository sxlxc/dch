module

public import DCH.Unified.Merger.SiteWorklist.Stack
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

/-- Keep the list cursors outside the scratch registers of the symbolic predicate. -/
abbrev Regs := Color.R + 16
abbrev Machine := Routine Regs 10
abbrev Memory := Store Regs 10
def addr (i : Fin 48) : Fin Regs :=
  if h : i.val < 32 then ⟨i.val,by unfold Regs Color.R;omega⟩
  else ⟨Color.R + (i.val-32),by unfold Regs Color.R;omega⟩

def bank : Fin 48 ↪ Fin Regs := ⟨addr,by
  intro i j e
  have := congrArg Fin.val e
  apply Fin.ext
  simp only [addr,Color.R] at this
  split_ifs at this <;> simp only at this <;> omega⟩
def view (s : Memory) : State := RegisterMap.gather bank s
def embed (p : Code) : Machine := RegisterMap.program p bank
def low (s : State) : Splitter.Mem := s.base (K:=16)
def seq (p q : Machine) := Routine.seq (bank 33) p q
def branch (i j : Fin 48) (p q : Machine) := ifEq (bank i) (bank j) p q

variable {s : Memory} {t : State} {p : Code} {w peak : ℕ}

theorem embed_runs (run : p.Runs (view s) t w peak) :
    ∃ u, (embed p).Runs s u w peak ∧ view u = t := by
  have go := RegisterMap.runs p bank s.reg run
  unfold view at go
  rw [RegisterMap.store_gather] at go
  exact ⟨_,go,RegisterMap.gather_store ..⟩

theorem port_eq (s : Memory) (i : Fin 32) :
    (s.base (R:=Color.R) (K:=16)).reg (Color.port i) = (low (view s)).reg i := by
  change s.reg _ = s.reg (addr _)
  congr 1
  apply Fin.ext
  simp [addr,i.isLt,Color.port]

def saved (s t : State) := ∀ i : Fin 48, 32 ≤ i.val → t.reg i = s.reg i

theorem saved.trans {s t u : State} (a : saved s t) (b : saved t u) : saved s u :=
  fun i h => (b i h).trans (a i h)

theorem call_runs {p : Routine Color.R 10} {t : Color.State}
    (run : p.Runs (s.base (R:=Color.R) (K:=16)) t w peak) :
    ∃ u, (p.bank 16).Runs s u w peak ∧ low (view u) = Splitter.ClosedTree.base t ∧
      saved (view s) (view u) := by
  let u := t.extend (s.extra (R:=Color.R) (K:=16))
  have go := p.bank_runs (s.extra (R:=Color.R) (K:=16)) run
  rw [Store.extend_base] at go
  refine ⟨u,go,?_,?_⟩
  · have e : u.base (R:=Color.R) (K:=16) = t := Store.base_extend ..
    have r : (low (view u)).reg = (Splitter.ClosedTree.base t).reg := by
      funext i
      rw [←port_eq,e]
      rfl
    exact congrArg (fun g => (⟨g,t.heap⟩ : Splitter.Mem)) r
  intro i hi
  let j : Fin 16 := ⟨i.val-32,by omega⟩
  have e : bank i = Fin.natAdd Color.R j := by
    apply Fin.ext
    simp [bank,addr,not_lt.mpr hi,j]
  change u.reg (bank i) = s.reg (bank i)
  rw [e]
  simp [u,Store.extend,Store.extra]

end DCH.Unified.Merger.SiteWorklist
