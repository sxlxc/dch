module

public import DCH.Incremental.ChainUpdate
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! Install the pivot and its two optional endpoint changes. Higher
registers hold the evolving root, left and right endpoint handles, the
new pivot handle and both input coordinates across each tree edit. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.NeighborPayload
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode Columns.TreeMachine
open IntervalTree.BTree.Addressed.DirectoryMachine (row)
open scoped Classical

abbrev Work := Store 26 4
abbrev WorkCode := Script 26 4

def slot (side : Bool) : Fin 26 := if side then 21 else 22
def setupPivot : WorkCode := ops [.assignment (.copy 20 0),.assignment (.copy 24 12),.assignment (.copy 25 13),
  .assignment (.copy 21 14),.assignment (.copy 22 3)]
def setupEnd (side : Bool) : WorkCode := ops [.assignment (.copy 20 0),
  .read (slot side) 0 12,.read (slot side) 1 13,
  (if side then .read 21 2 14 else .assignment (.copy 23 14)),
  (if side then .assignment (.copy 23 3) else .read 22 3 3)]
def savePivot : WorkCode := ops [.assignment (.copy 0 20),.assignment (.copy 16 23)]
def saveEnd : WorkCode := assign (.copy 0 20)
def publishOne (pivot_ : Bool) : Routine 26 4 := .seq 0 (putRecord.bank 9) ((if pivot_ then savePivot else saveEnd).code 0)

def EndHeld (s u : Work) := ∀ j : Fin 26,21≤j.val → u.reg j=s.reg j
def PivotHeld (s u : Work) := ∀ j : Fin 26,21≤j.val → j≠23 → u.reg j=s.reg j

theorem publishOne_runs {ids read t} (s : Work) (v : Nbr) (chain : Chain s.heap ids read t)
    (pv : Bool) (root_ : s.reg 0=root t) (x : s.reg 12=.scalar v.point.1) (y : s.reg 13=.scalar v.point.2)
    (left : Links ids read (s.reg 14) v.prev) (right : Links ids read (s.reg 3) v.next) :
    ∃ u w js g,(publishOne pv).Runs s u (insertionRate*(t.depth+1)+26) (s.size+2) ∧
      u.reg 20=root w ∧ Change s.heap ids read t u.heap js g w ∧ contents g w=(write (contents read t) v).1 ∧
      js.card ≤ ids.card+1 ∧ PivotHeld s u ∧
      (if pv then Handle js g (u.reg 23) (some v) else EndHeld s u) := by
  obtain ⟨b,w,a,call,pub⟩ := putRecord_runs (s.base (R:=17) (K:=9)) v chain root_ x y left right
  let z := b.extend (s.extra (R:=17) (K:=9))
  have made := putRecord.bank_runs (s.extra (R:=17) (K:=9)) call
  rw [Store.extend_base] at made
  have high (i : Fin 26) (hi : 17 ≤ i.val) : z.reg i=s.reg i := by
    obtain ⟨j,ej⟩ : ∃ j : Fin 9,i=Fin.natAdd 17 j := ⟨⟨i.val-17,by omega⟩,Fin.ext (by simp;omega)⟩
    subst i;simp [z,Store.extend,Store.extra]
  have sz : z.size≤s.size+2 := call.output_size
  cases pv with
  | false =>
    let u := z.put 20 (z.reg 0)
    have end_ := (saveEnd.sound 0 (show saveEnd.exec z=some u from rfl)).1
    have keep : EndHeld s u := by
      intro j hj
      exact (Function.update_of_ne (show j≠20 by intro e;subst j;contradiction) ..).trans (high j (by omega))
    exact ⟨u,w,_,_,(Routine.seq_runs 0 made end_).mono (by change _+1+1≤_;omega) (by change max (s.size+2) z.size≤_;omega),
      pub.root,pub.change chain.catalog,pub.value,Finset.card_insert_le ..,fun j hj _ => keep j hj,keep⟩
  | true =>
    let u := (z.put 20 (z.reg 0)).put 23 (z.reg 16)
    have end_ := (savePivot.sound 0 (show savePivot.exec z=some u from rfl)).1
    refine ⟨u,w,_,_,(Routine.seq_runs 0 made end_).mono (by change _+1+4≤_;omega) (by change max (s.size+2) z.size≤_;omega),
      pub.root,pub.change chain.catalog,pub.value,Finset.card_insert_le ..,?_,pub.handle⟩
    intro j hj n23
    exact (Function.update_of_ne n23 ..).trans ((Function.update_of_ne (show j≠20 by intro e;subst j;contradiction) ..).trans (high j (by omega)))

def putPivot : Routine 26 4 := .seq 0 (setupPivot.code 0) (publishOne true)

theorem putPivot_runs {ids read t} (s : Work) (p : Point) (l r : Option Nbr) (chain : Chain s.heap ids read t)
    (root_ : s.reg 20=root t) (x : s.reg 24=.scalar p.1) (y : s.reg 25=.scalar p.2)
    (left : Handle ids read (s.reg 21) l) (right : Handle ids read (s.reg 22) r) :
    ∃ u w js g,putPivot.Runs s u (insertionRate*(t.depth+1)+40) (s.size+2) ∧
      u.reg 20=root w ∧ Change s.heap ids read t u.heap js g w ∧ contents g w=(write (contents read t) (pivot p l r)).1 ∧
      js.card ≤ ids.card+1 ∧ PivotHeld s u ∧ Handle js g (u.reg 23) (some (pivot p l r)) := by
  let z := ((((s.put 0 (s.reg 20)).put 12 (s.reg 24)).put 13 (s.reg 25)).put 14 (s.reg 21)).put 3 (s.reg 22)
  have prep := (setupPivot.sound 0 (show setupPivot.exec s=some z from rfl)).1
  obtain ⟨u,w,js,g,run,root',state,val,cap,held,handle⟩ := publishOne_runs z (pivot p l r) chain true root_ x y left.link right.link
  refine ⟨u,w,js,g,(Routine.seq_runs 0 prep run).mono (by change 10+1+_≤_;omega) (by change max s.size (s.size+2)≤_;omega),
    root',state,val,cap,?_,handle⟩
  intro j hj ne
  exact (held j hj ne).trans (by have e0 : j≠0 := by omega
                                 have e3 : j≠3 := by omega
                                 have e12 : j≠12 := by omega
                                 have e13 : j≠13 := by omega
                                 have e14 : j≠14 := by omega
                                 simp [z,Store.put,e0,e3,e12,e13,e14])

end DCH.Incremental.NeighborPayload
