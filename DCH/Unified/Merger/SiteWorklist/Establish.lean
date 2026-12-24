module

public import DCH.Unified.Merger.SiteWorklist.Outer
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Ray
open SymbolicApply PerturbCmp
open Splitter.ClosedTree (Run)

def boundReg (back : Bool) : Fin 48 := if back then 36 else 35
def endReg (back : Bool) : Fin 48 := if back then 38 else 37
def face (back : Bool) : Fin 10 := if back then 3 else 2

structure Exit where
  back : Bool
  ray : SymShortcut
  chain : List Vertex
  stop : Word
  established : Word

namespace Exit

def remaining (e : Exit) := remainder e.ray e.chain
def charge (e : Exit) := e.chain.length-e.remaining.length+1

def update (e : Exit) (x : Site) : Site :=
  let cur := front e.stop e.remaining
  if e.back then
    { x with cell := { x.cell with rightBound := e.established, outerTail := cur } }
  else { x with cell := { x.cell with leftBound := e.established, outerHead := cur } }

def Stored (e : Exit) (f : Rows 10) (x : Site) :=
  (if e.back then x.cell.outerTail else x.cell.outerHead) = front e.stop e.chain ∧
  Chain f e.back e.stop e.chain ∧
  ∃ i r j u, (if e.back then x.cell.rightBound else x.cell.leftBound) = .ptr i ∧
    f.lookup i = some r ∧ r 0 = Kind.selected.tag ∧ r 4 = .ptr j ∧
    r 5 = e.stop ∧ MergerReplace.Probe.Line f (r (face e.back)) e.ray ∧
    e.established = .ptr j ∧ f.lookup j = some u ∧ u 0 = Kind.established.tag ∧
    u 1 = r 1 ∧ u (face e.back) = r (face e.back)

theorem Stored.mono {e : Exit} {x : Site} {f g : Rows 10} (st : e.Stored f x)
    (inc : Seed.Contains f g) : e.Stored g x := by
  obtain ⟨cur,ch,i,r,j,u,p,l,tag,ptr,end_,line,a,k,rest⟩ := st
  exact ⟨cur,Inversion.chain_mono ch inc,i,r,j,u,p,inc _ _ l,tag,ptr,end_,
    lineAt.mono (l:=some e.ray) line inc,a,inc _ _ k,rest⟩

theorem paid (e : Exit) (x : Site) (other : Kind) :
    let unitCost := fun (k : Kind) n =>
      if e.back then units (eligible x) n other k x.cell.closed
      else units (eligible x) n k other x.cell.closed
    unitCost .established e.remaining.length + e.charge = unitCost .selected e.chain.length := by
  have le : e.remaining.length ≤ e.chain.length :=
    (List.dropWhile_suffix (l:=e.chain) (fun v => strictlyAbove v.point e.ray)).length_le
  cases e.back <;> simp [units,charge,Kind.role,DCH.Merger.sitePotential,
    DCH.Merger.BoundaryRole.credit] <;> omega

end Exit

def prepare (b : Bool) : Micro := .seqList [
  .copy (endReg b) 1,.clear 3,.read (boundReg b) (face b) 4,
  .read (boundReg b) 5 5,.read (boundReg b) 4 6,.clear 27,.const 1 29]

def adjust (b : Bool) : Micro := .seq (.copy 1 (endReg b)) (.copy 6 (boundReg b))

theorem lift_runs {s : Memory} {t : Splitter.Mem} {p : Routine Color.R 10} {w n}
    (r : Run p (low (view s)) t w n) :
    ∃ u, (p.bank 16).Runs s u w n ∧ low (view u) = t ∧ saved (view s) (view u) := by
  let a := s.base (R:=Color.R) (K:=16)
  have same : low (view s) = Splitter.ClosedTree.base a := by
    have e : (low (view s)).reg = (Splitter.ClosedTree.base a).reg :=
      funext fun i => (port_eq s i).symm
    exact congrArg (fun g => (⟨g,s.heap⟩ : Splitter.Mem)) e
  obtain ⟨extra,run⟩ := r (a.extra (R:=32))
  rw [same,Splitter.ClosedTree.base,Store.extend_base] at run
  obtain ⟨u,go,eq,save⟩ := call_runs (s:=s) run
  exact ⟨u,go,eq.trans (Store.base_extend ..),save⟩

end Ray

end DCH.Unified.Merger.SiteWorklist
