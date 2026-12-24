module
public import DCH.Unified.Merger.Splitter.ClosedQuery
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.ClosedTree
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut CertRefine
open OracleArray.ProbeTree ProtectedSearch
open scoped Classical

open Color (port)
def tmp (i : Fin SymbolicApply.MarkRegs) : Fin Color.R := Fin.natAdd 32 i

def saveLines : Step Color.R 10 := .seq (.copy (port 4) (tmp 0)) (.copy (port 5) (tmp 1))
def restoreLines : Step Color.R 10 := .seq (.copy (tmp 0) (port 4)) (.copy (tmp 1) (port 5))
def transferCode := seq (saveLines.toRoutine (port 27))
  (seq (liftCode transferCell) (restoreLines.toRoutine (port 27)))

theorem high_ne (i : Fin 32) (j : Fin SymbolicApply.MarkRegs) : port i ≠ tmp j := by
  intro eq
  have e : i.val = 32+j.val := congrArg Fin.val eq
  omega

theorem transfer_lift {s u : Mem} {w peak : ℕ} (r : transferCell.Runs s u w peak) :
    Run transferCode s ((u.put 4 (s.reg 4)).put 5 (s.reg 5)) (w+8) peak := by
  intro e
  let a := ((s.extend e).put (tmp 0) (s.reg 4)).put (tmp 1) (s.reg 5)
  have keep : base a = s := by
    cases s
    simp only [a,base,Store.base,Store.put,Store.mk.injEq]
    refine ⟨?_,rfl⟩
    funext i
    simp [show Fin.castAdd SymbolicApply.MarkRegs i = port i from rfl,high_ne]
  have prep : (saveLines.toRoutine (port 27)).Runs (s.extend e) a 3 s.size := by
    refine (Step.sound _ _ ?_).1
    simp [saveLines,Step.exec,a,Store.put,high_ne]
  let f : Extra := a.extra
  have mid := transferCell.bank_runs f r
  have head : s.extend f = a := by
    calc
      _ = (base a).extend f := congrArg (fun v : Mem => v.extend f) keep.symm
      _ = a := Store.extend_base a
  rw [head] at mid
  let b := u.extend f
  have high (j : Fin SymbolicApply.MarkRegs) : b.reg (tmp j) = a.reg (tmp j) := by
    simp [b,Store.extend,tmp,f,Store.extra]
  let t := (b.put (port 4) (s.reg 4)).put (port 5) (s.reg 5)
  have ne : tmp 0 ≠ tmp 1 := by decide
  have last : (restoreLines.toRoutine (port 27)).Runs b t 3 u.size := by
    refine (Step.sound _ _ ?_).1
    simp [restoreLines,Step.exec,t,Store.put,(high_ne 4 1).symm,high,a,ne]
  have out : base t = (u.put 4 (s.reg 4)).put 5 (s.reg 5) := by
    simp only [base,Store.base,t,Store.put,Store.mk.injEq]
    refine ⟨?_,rfl⟩
    funext i
    simp [b,Store.extend,port,Function.update_apply]
  refine ⟨t.extra,?_⟩
  rw [←out,base,Store.extend_base]
  have := prep.output_size
  have hs : s.size ≤ peak := r.input_size
  have ht := r.output_size
  exact (Routine.seq_runs (port 27) prep (Routine.seq_runs (port 27) mid last)).mono
    (by omega) (by omega)

theorem transfer_runs {s : Mem} {xs ys : List Item} {i : Item} {p : ℕ} {h f g : Rows}
    (a : OpenTreeRep s xs p h g) (packet : Packet f (i::ys) g)
    (cursor : s.reg 31 = .ptr i.addr) (ord : ∀ x ∈ xs, x.key < i.key) :
    ∃ t b q h' g' w, Run transferCode s t w (f.keys.card+ys.length+2*(xs.length+1)+1) ∧
      OpenTreeRep t (xs ++ [⟨b,i.key,i.payload⟩]) q h' g' ∧
      Packet f ys g' ∧ t.reg 31 = firstPtr ys ∧ t.reg 30 = s.reg 30 ∧
      t.reg 4 = s.reg 4 ∧ t.reg 5 = s.reg 5 ∧
      w + C_pot_ins*q ≤ C_pot_ins*p + extendCost+18 := by
  obtain ⟨u,b,q,a',g',w,run,rep,tail,cur,stable,fee⟩ := transferCell_runs a packet cursor ord
  refine ⟨_,b,q,a',g',_,transfer_lift run,?_,tail,?_,?_,?_,?_,by omega⟩
  · refine ⟨?_,rep.heap,rep.disj,?_,?_,?_,?_,?_⟩ <;>
      simp +decide [Store.put,rep.shape,rep.left,rep.right,rep.count,rep.null,rep.unit]
  all_goals simp +decide [Store.put,cur,stable]

end DCH.Unified.Merger.Splitter.ClosedTree
