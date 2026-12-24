module

public import DCH.Hull.ChartSlotGroveResult
import Mathlib.Tactic

/-! Descending to the bottom pair takes 45 instructions per skipped two-level join, without allocating any records. -/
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

def shift : Descent.Program := .seq 0 advance (probe.code 0)
def down : Descent.Program := .repeatWhile Descent.gate 0 shift

set_option maxRecDepth 4096 in
theorem down_runs (trail : Trail hs ranks d p H node x (n+1) S) (more : Extends H J)
    (ok : Descent.Ready s J mate m frame) (closed : Lift.Closed J)
    (here : Cursor s (d.base p) x.addr w) (live : Lift.Live J w) (mark : s.reg 7=flag n) :
    ∃t k K,∃e : Destination hs ranks d p K,
      down.Runs s t (45*n+1) s.size ∧ Untouched s t ∧ Descent.Ready t K mate k frame ∧
      Cursor t (d.base p) e.scene.x.addr e.back ∧ Kept J m mate K k mate ∧
      Backlinks J K (2*n+3) ∧ Lift.Closed K ∧ Lift.Live K e.back ∧
      Reached hs ranks d p K H node x n J w e S := by
  induction n generalizing H J s m node x w S with
  | zero =>
    cases trail with
    | more v tail =>
      have stop : Descent.gate.target s=some false := by
        rw [Descent.gate,Comparison.target,here.nil_,mark];rfl
      have base : Vertical v.prior (d.base p) v.nodeOf v.z.addr 0 := tail.path
      exact ⟨s,m,J,⟨H,v,base,more,w⟩,Routine.while_done stop,fun _ _ => rfl,ok,here,Kept.refl ..,
        ⟨rfl,fun _ _ _ => rfl,fun _ => .inl rfl⟩,closed,live,.halt v base more w⟩
  | succ n ih =>
    cases trail with
    | more v tail =>
      have go : Descent.gate.target s=some true := by
        rw [Descent.gate,Comparison.target,here.nil_,mark];rfl
      obtain ⟨u,z,step,held,ready,cur,spare,_,safe,ptr⟩ :=
        advance_runs v tail more ok closed here live
      obtain ⟨a,probe_,same,valid,at_,marker_⟩ := inspect_runs tail (v.below more) ready cur
      obtain ⟨t,k,K,e,loop,rest,final_,point,kept,links,closed',live',path⟩ :=
        ih tail (v.below more) valid safe at_ ptr marker_
      obtain ⟨all_,back,next_⟩ := stacked v tail more links
      have shift_ : shift.Runs s a 43 s.size :=
        (Routine.seq_runs 0 step probe_).mono le_rfl (max_le le_rfl step.output_size)
      have full := Routine.while_step (reg:=0) go shift_ loop
      exact ⟨t,k,K,e,full.mono (by omega) (by have := shift_.output_size;omega),
        held.trans (same.trans rest),final_,point,spare.trans kept,all_,closed',live',
        .push v tail more back next_ path⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
