module

public import DCH.Hull.ChartSlotGroveLeave
import Mathlib.Tactic

/-! Probe exactly three downward occurrence links in the six-field implementation, stopping just above the terminal pair. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Program Fragment Ready Untouched gate marker step Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

def scanDown : Descent.Fragment :=
  ops [.read 3 4 4,.read 4 1 4,.read 4 4 4,.read 4 1 4,.read 4 4 4,.read 4 1 4]

def probe : Descent.Fragment := .seq scanDown
  (.branch (.equal 4 6) (assign (.constant 1 7)) (assign (.clear 7)))

structure Cursor (s : Machine) (base i : ℕ) (prev : Word) : Prop where
  arg : s.reg 0=.ptr base
  prev_ : s.reg 2=prev
  cell : s.reg 3=.ptr i
  nil_ : s.reg 6=.nil

theorem probe_runs {f : ℕ} {last : Word}
    (ok : Descent.Ready s H mate m frame)
    (at_ : Cursor s base i w)
    (first : FingerTree.Code.read H i 5=some (.ptr j))
    (middle : FingerTree.Code.read H j 5=some (.ptr f))
    (next_ : FingerTree.Code.read H f 5=some last) :
    ∃t,(probe.code 0).Runs s t 15 s.size ∧ Untouched s t ∧
      Descent.Ready t H mate m frame ∧ Cursor t base i w ∧ t.reg 7=marker last := by
  obtain ⟨u,hu,xu⟩ := Option.map_eq_some_iff.mp first
  obtain ⟨v,hv,xv⟩ := Option.map_eq_some_iff.mp middle
  obtain ⟨z,hz,xz⟩ := Option.map_eq_some_iff.mp next_
  obtain ⟨⟨a,ha,_,ra⟩,b,hb,rb⟩ := ok.access hu
  obtain ⟨⟨c,hc,_,rc⟩,d,hd,rd⟩ := ok.access hv
  obtain ⟨⟨e,he,_,re⟩,g,hg,rg⟩ := ok.access hz
  let t := s.put 4 last
  let out := t.put 7 (marker last)
  have reads : scanDown.exec s=some t := by
    simp [scanDown,ops,Script.exec,Atom.exec,Store.put,t,at_.cell,ha,ra,hb,rb,xu,hc,rc,hd,rd,xv,he,re,hg,rg,xz]
  have run : probe.exec s=some out := by
    rw [probe,Script.exec,reads]
    by_cases eq : last=.nil <;>
      simp [assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,out,t,Store.put,marker,at_.nil_,eq]
  refine ⟨out,(probe.sound 0 run).1,?_,⟨ok.heap,ok.dis,ok.packed_,ok.release⟩,
    ⟨at_.arg,at_.prev_,at_.cell,at_.nil_⟩,rfl⟩
  intro a ha
  rcases ha with rfl|rfl|large
  · rfl
  · rfl
  · have ne (i : Fin 37) (lt : i.val<8) : a≠i := fun eq => Nat.not_lt_of_ge large (eq.symm ▸ lt)
    simp [out,t,Store.put,Function.update_of_ne (ne 4 (by decide)),
      Function.update_of_ne (ne 7 (by decide))]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
