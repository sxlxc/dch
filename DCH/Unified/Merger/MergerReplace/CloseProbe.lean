module

public import DCH.Unified.Merger.MergerReplace.Oracle
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical


namespace Probe
open SymbolicApply SplitterIO
open Color (port)
open Splitter (values)

def input (i : Fin 11) := Color.bank (markReg i)
def load : Step Color.R 10 := .seq (.copy (input 0) (port 4)) (.copy (input 1) (port 5))
def thenQuery (P : Splitter.Code) :=
  Routine.seq (port 27) (P.bank MarkRegs) (.seq (port 27) (load.toRoutine (port 27)) routine)

variable {base frame h : Rows 10} {side : Bool} {ps : List Point} {xs : List Item}
    {red blue : SymShortcut} {s : Color.State} {c : ProtectedColoring (values xs).length}

private theorem apart (i : Fin 32) (j : Fin 11) : port i ≠ input j := by
  intro e
  have x := congrArg Fin.val e
  change i.val = 32+(markReg j).val at x
  omega

private theorem charge (k m u z p b a g : ℕ)
    (h : k+u ≤ p+b) (q : m+(1+a)*z ≤ (1+a)*(u+g)) :
    k+1+(3+1+m)+(1+a)*z ≤ (1+a)*(p+b+g)+5 := by
  have w := Splitter.Full.weighted (c:=a) h
  rw [Nat.mul_add (1+a) u] at q
  rw [Nat.mul_add (1+a) (p+b)]
  omega

theorem thenQuery_runs {P : Splitter.Code} {v : Splitter.Mem} {u k p b : ℕ}
    {old : ProtectedColoring (values xs).length}
    (run : P.Runs (s.base (R:=32) (K:=MarkRegs)) v k
      (frame.keys.card+physSplitter.C*(1+ps.length)))
    (heap : v.heap = h ∪ frame) (sep : h.Disjoint frame)
    (closed : physSplitter.closed (v.reg 0) (values xs) old u h)
    (fee : k+u ≤ p+b) (data : Seed.Payloads base side ps xs)
    (inc : Seed.Contains base frame) (shrink : old.Shrinks c)
    (r : Line frame (s.reg (input 0)) red) (l : Line frame (s.reg (input 1)) blue)
    (colors : Colors side ps red blue c) :
    ∃ t z work, (thenQuery P).Runs s t work (frame.keys.card+physSplitter.C*(1+ps.length)) ∧
      Reply physSplitter.closed physSplitter.scale (values xs) c t frame z ∧
      work+(1+oracleCost)*z ≤ (1+oracleCost)*(p+b+physSplitter.C)+5 := by
  let extra := s.extra (R:=32) (K:=MarkRegs)
  let y : Color.State := v.extend extra
  have go := P.bank_runs extra run
  unfold extra at go
  rw [Store.extend_base] at go
  have high (i) : y.reg (input i) = s.reg (input i) := by
    change y.reg (Fin.natAdd 32 (markReg i)) = s.reg (Fin.natAdd 32 (markReg i))
    simp [y,Store.extend,extra,Store.extra]
  have low : y.reg (port 0) = v.reg 0 := by simp [y,Store.extend,port]
  let w := (y.put (port 4) (s.reg (input 0))).put (port 5) (s.reg (input 1))
  have ev : load.exec y = some w := by
    simp [load,Step.exec,w,Store.put,Ne.symm (apart 4 1),high]
  have move : (load.toRoutine (port 27)).Runs y w 3 y.size := (Step.sound _ _ ev).1
  have diff {i j : Fin 32} (ne : i ≠ j) : port i ≠ port j := fun e => ne (Fin.castAdd_inj.mp e)
  have first : w.reg (port 0) = v.reg 0 := by
    simp [w,Store.put,diff (show (0:Fin 32) ≠ 4 by decide),diff (show (0:Fin 32) ≠ 5 by decide),low]
  have one : w.reg (port 4) = s.reg (input 0) := by
    simp [w,Store.put,diff (show (4:Fin 32) ≠ 5 by decide)]
  have two : w.reg (port 5) = s.reg (input 1) := by simp [w,Store.put]
  obtain ⟨t,z,m,probe,reply,price⟩ := query_runs (s:=w) (first.symm ▸ closed)
    data inc heap sep shrink (one.symm ▸ r) (two.symm ▸ l) colors
  have sz : y.size ≤ frame.keys.card+physSplitter.C*(1+ps.length) := go.output_size
  exact ⟨t,z,_,(Routine.seq_runs (port 27) go (Routine.seq_runs (port 27) move probe)).mono
    le_rfl (by omega),reply,charge _ _ _ _ _ _ _ _ fee price⟩

def closeQuery := thenQuery physSplitter.close

theorem closeQuery_runs {p : ℕ}
    (tree : Splitter.OpenTreeRep (s.base (R:=32) (K:=MarkRegs)) xs p h frame)
    (data : Seed.Payloads base side ps xs) (inc : Seed.Contains base frame)
    (r : Line frame (s.reg (input 0)) red) (l : Line frame (s.reg (input 1)) blue)
    (colors : Colors side ps red blue c) :
    ∃ t z work, closeQuery.Runs s t work (frame.keys.card+physSplitter.C*(1+ps.length)) ∧
      Reply physSplitter.closed physSplitter.scale (values xs) c t frame z ∧
      work+(1+oracleCost)*z ≤ (1+oracleCost)*(physSplitter.scale*p+
        physSplitter.C*(1+ps.length)+physSplitter.C)+5 := by
  obtain ⟨v,u,g,k,run,heap,sep,closed,fee⟩ := physSplitter.close_runs tree
  have len : xs.length = ps.length := List.Forall₂.length_eq data
  rw [len] at run fee
  exact thenQuery_runs run heap sep closed fee data inc
    ⟨Nat.le_of_lt_succ c.redEnd.isLt,Nat.zero_le _⟩ r l colors

end Probe

end DCH.Unified.Merger.MergerReplace
