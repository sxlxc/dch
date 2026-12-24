module

public import DCH.Hull.ChartSlotGroveDescend
import Mathlib.Tactic

/-! Open a visible occurrence at a promoted rank and recover the bottom Join, preserving the caller's registration and rank ports. -/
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
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

def beginDown : Descent.Fragment :=
  ops [.assignment (.copy 2 3),.assignment (.clear 2),.assignment (.clear 6)]

def seek : Descent.Program := .seq 0 (beginDown.code 0) (.seq 0 (probe.code 0) down)

theorem beginDown_runs (ok : Descent.Ready s H mate m frame) (arg : s.reg 0=.ptr base)
    (slot : s.reg 2=.ptr i) :
    ∃t,(beginDown.code 0).Runs s t 6 s.size ∧ Untouched s t ∧ Descent.Ready t H mate m frame ∧
      Cursor t base i .nil := by
  let t := ((s.put 3 (s.reg 2)).put 2 .nil).put 6 .nil
  have ev : beginDown.exec s=some t := by
    simp [beginDown,ops,Script.exec,Atom.exec,Store.put,Assignment.eval,t]
  refine ⟨t,(beginDown.sound 0 ev).1,?_,⟨ok.heap,ok.dis,ok.packed_,ok.release⟩,
    ⟨arg,rfl,slot,rfl⟩⟩
  intro a ha
  rcases ha with rfl|rfl|large
  · rfl
  · rfl
  · have ne (i : Fin 37) (lt : i.val<8) : a≠i := fun eq => Nat.not_lt_of_ge large (eq.symm ▸ lt)
    simp [t,Store.put,Function.update_of_ne (ne 2 (by decide)),
      Function.update_of_ne (ne 3 (by decide)),Function.update_of_ne (ne 6 (by decide))]

/-- Input registers 0, 1, 2 carry the permanent base, active header and
occurrence. The descent reads its headers through the occurrence links
and leaves the owner in register 8. Registers 2 and 3 now identify the
return stack and the upper occurrence of the final pair. -/
theorem seek_runs (trail : Trail hs ranks d p H node x (n+1) S)
    (ok : Descent.Ready s H mate m frame) (closed : Lift.Closed H)
    (arg : s.reg 0=.ptr (d.base p)) (slot : s.reg 2=.ptr x.addr) :
    ∃t k K,∃e : Destination hs ranks d p K,
      seek.Runs s t (45*n+24) s.size ∧ Untouched s t ∧ Descent.Ready t K mate k frame ∧
      Cursor t (d.base p) e.scene.x.addr e.back ∧ Kept H m mate K k mate ∧
      Backlinks H K (2*n+3) ∧ Lift.Closed K ∧ Lift.Live K e.back ∧
      Reached hs ranks d p K H node x n H .nil e S := by
  obtain ⟨u,a,held,ready,here⟩ := beginDown_runs ok arg slot
  obtain ⟨v,b,kept,ready',cur,tag⟩ := inspect_runs trail (Extends.refl H) ready here
  obtain ⟨t,k,K,e,loop,rest,done_,out⟩ :=
    down_runs trail (Extends.refl H) ready' closed cur (by intro i eq;cases eq) tag
  have full := Routine.seq_runs 0 a (Routine.seq_runs 0 b loop)
  have := a.output_size
  have := b.output_size
  exact ⟨t,k,K,e,full.mono (by omega) (by omega),held.trans (kept.trans rest),done_,out⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
