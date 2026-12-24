module

public import DCH.Hull.ChartSlotGroveBridge
import Mathlib.Tactic

/-! Testing for a terminal pair and advancing the physical stack by one two-level join. -/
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

def flag (n : ℕ) : Word := if n=0 then .scalar 1 else .nil

theorem inspect_runs (trail : Trail hs ranks d p H node x (n+1) S) (more : Extends H J)
    (ok : Descent.Ready s J mate m frame) (here : Cursor s (d.base p) x.addr w) :
    ∃t,(probe.code 0).Runs s t 15 s.size ∧ Untouched s t ∧
      Descent.Ready t J mate m frame ∧ Cursor t (d.base p) x.addr w ∧ t.reg 7=flag n := by
  cases trail with
  | more v tail =>
    have upper := Merger.Physical.SourceSplice.Extends.read more v.fromTop
    have lower := Merger.Physical.SourceSplice.Extends.read more v.fromMiddle
    have prior := v.pair.extends_.trans more
    have path := tail.path
    cases n with
    | zero =>
      cases path with
      | leaf _ _ last =>
        exact probe_runs ok here upper lower (Merger.Physical.SourceSplice.Extends.read prior last.end_)
    | succ n =>
      rw [Nat.mul_succ] at path
      cases path with
      | push _ _ link _ _ =>
        exact probe_runs ok here upper lower (Merger.Physical.SourceSplice.Extends.read prior link)

def advance : Descent.Program := .seq 0 (Descent.step.code 0) (Descent.step.code 0)

theorem advance_runs (v : Layer hs ranks d p H)
    (tail : Trail hs ranks d p v.prior v.nodeOf v.z n v.chosen.lines) (more : Extends H J)
    (ok : Descent.Ready s J mate m frame) (closed : Lift.Closed J)
    (here : Cursor s (d.base p) v.x.addr w) (live : Lift.Live J w) :
    let D := v.stack J w
    ∃t k,advance.Runs s t 27 s.size ∧ Untouched s t ∧ Descent.Ready t D mate k frame ∧
      Cursor t (d.base p) v.z.addr (.ptr v.y.addr) ∧ Kept J m mate D k mate ∧
      Backlinks J D (2*n+3) ∧ Lift.Closed D ∧ Lift.Live D (.ptr v.y.addr) := by
  have upper := (Above.extend more).path (v.path tail.path)
  have mid := (Above.extend more).path (v.mid_path tail)
  have first := Merger.Physical.SourceSplice.Extends.read more v.fromTop
  have second := Merger.Physical.SourceSplice.Extends.read more v.fromMiddle
  obtain ⟨u,z,run,held,ready,cur,kept⟩ := leave_runs ok here.arg here.prev_ here.cell here.nil_ upper
  obtain ⟨one,_⟩ := back_link upper w
  obtain ⟨t,k,run',held',ready',cur',kept'⟩ := Descent.step_runs ready cur
    ((one.same _ _ (by decide)).trans first) (one.path mid)
  obtain ⟨two,_⟩ := Backlinks.return_ (one.path mid) v.x.addr
  have full_ := Routine.seq_runs 0 run run'
  have all_ := one.compose two
  refine ⟨t,k,full_.mono le_rfl (max_le le_rfl run.output_size),held.trans held',ready',
    ⟨cur'.base_,cur'.cell,Option.some.inj (cur'.next.symm.trans
      ((all_.same _ _ (by decide)).trans second)),cur'.empty⟩,kept.trans kept',all_,?_,?_⟩
  · apply Descent.field_closed (Descent.field_closed closed _ _ live)
    intro a eq
    change a∈(setField J v.x.addr 4 w).keys
    rw [set_keys]
    obtain ⟨_,rd,_⟩ := Option.map_eq_some_iff.mp upper.origin.1.payload
    exact (Word.ptr.inj eq) ▸ Finmap.mem_of_lookup_eq_some rd
  · intro a eq
    change a∈(v.stack J w).keys
    rw [Layer.stack,set_keys,set_keys]
    obtain ⟨_,rd,_⟩ := Option.map_eq_some_iff.mp mid.origin.1.payload
    exact (Word.ptr.inj eq) ▸ Finmap.mem_of_lookup_eq_some rd

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
