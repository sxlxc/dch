module

public import DCH.Incremental.PublishChain
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! Convert the two resident endpoint handles to the open scalar interval
used by the deletion loop. Keep each handle for the later relinking step. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.NeighborPayload
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode Columns.TreeMachine WindowSearchMachine
open scoped Classical

theorem bank_high {R K F : ℕ} (s : Store (R+K) F) (b : Store R F) (i : Fin (R+K)) (hi : R ≤ i.val) :
    (b.extend (s.extra (K:=K))).reg i=s.reg i := by
  obtain ⟨j,ej⟩ : ∃ j : Fin K,i=Fin.natAdd R j := ⟨⟨i.val-R,by omega⟩,Fin.ext (by simp;omega)⟩
  subst i;simp [Store.extend,Store.extra]

def restoreInput : WorkCode := ops [.assignment (.copy 20 0),.assignment (.copy 24 1),.assignment (.copy 25 2)]
def restoredInput (s : Work) := ((s.put 0 (s.reg 20)).put 1 (s.reg 24)).put 2 (s.reg 25)
def locateEnds : Routine 26 4 := .seq 0 (restoreInput.code 0) ((pair true).bank 10)

theorem locateEnds_runs {ids read t S} (s : Work) (p : Point) (chain : Chain s.heap ids read t)
    (rep : Incremental.Rep (contents read t) S) (ptr : s.reg 20=root t) (x : s.reg 24=.scalar p.1) (y : s.reg 25=.scalar p.2) :
    ∃ u,locateEnds.Runs s u (pairRate true*(t.depth+1)+8) s.size ∧ u.heap=s.heap ∧
      Handle ids read (u.reg 14) (endRecord true (contents read t) p) ∧
      Handle ids read (u.reg 3) (endRecord false (contents read t) p) ∧
      u.reg 20=root t ∧ u.reg 24=.scalar p.1 ∧ u.reg 25=.scalar p.2 := by
  let m := restoredInput s
  obtain ⟨b,walk,mem,_,_,_,_,_,left,right⟩ := pair_runs (chain.queries rep) (m.base (K:=10)) rfl true p ptr x y
  let u := b.extend (m.extra (K:=10))
  have actual := (pair true).bank_runs (m.extra (K:=10)) walk
  rw [Store.extend_base] at actual
  have whole := Routine.seq_runs 0 (restoreInput.sound 0 (show restoreInput.exec s=some m from rfl)).1 actual
  exact ⟨u,whole.mono (by change 6+1+_≤_;omega) (by change max s.size s.size≤s.size;simp),mem,
    selectedHandle chain true (keep true p) left,selectedHandle chain false (keep false p) right,
    (bank_high (K:=10) m b 20 (by decide)).trans ptr,(bank_high (K:=10) m b 24 (by decide)).trans x,(bank_high (K:=10) m b 25 (by decide)).trans y⟩

def saveEnds : WorkCode := ops [.assignment (.copy 14 21),.assignment (.copy 3 22),.assignment (.copy 20 18),
  .assignment (.clear 19),.assignment (.clear 15)]
def savedEnds (s : Work) :=
  ((((s.put 21 (s.reg 14)).put 22 (s.reg 3)).put 18 (s.reg 20)).put 19 .nil).put 15 .nil

def column (src dst : Fin 26) : WorkCode := .branch (.equal src 15) (assign (.clear dst)) (load src 0 dst)

theorem column_exec {ids read h} (cat : Catalog h ids read) (s : Work) (mem : s.heap=h) (src dst : Fin 26)
    (zero : s.reg 15=.nil) (o : Option Nbr) (rep : Handle ids read (s.reg src) o) :
    (column src dst).exec s=some (s.put dst (WindowErase.bound (o.map key))) := by
  cases o with
  | none =>
    change s.reg src=.nil at rep
    simp [column,Script.exec,Comparison.target,rep,zero,assign,Atom.exec,Assignment.eval,WindowErase.bound]
  | some v =>
    obtain ⟨⟨a,am,ptr⟩,val⟩ := rep
    obtain ⟨xs,rd,first⟩ := cat.table a am
    rw [ptr] at val
    simp [column,Script.exec,Comparison.target,load,Atom.exec,zero,ptr,mem,rd,first,val,WindowErase.bound]

def bounds : WorkCode := .seq saveEnds (.seq (column 21 16) (column 22 17))

theorem bounds_exec {ids read h} (cat : Catalog h ids read) (s : Work) (mem : s.heap=h) (l r : Option Nbr)
    (left : Handle ids read (s.reg 14) l) (right : Handle ids read (s.reg 3) r) :
    let z := ((savedEnds s).put 16 (WindowErase.bound (l.map key))).put 17 (WindowErase.bound (r.map key))
    bounds.exec s=some z := by
  let m := savedEnds s
  let b := m.put 16 (WindowErase.bound (l.map key))
  have first := column_exec cat m mem 21 16 rfl l left
  have second := column_exec cat b mem 22 17 rfl r right
  rw [bounds,Script.exec,show saveEnds.exec s=some m from rfl,Option.bind_some,Script.exec,first,Option.bind_some]
  exact second

end DCH.Incremental.NeighborPayload
