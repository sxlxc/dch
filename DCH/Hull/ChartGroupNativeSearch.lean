module

public import DCH.Hull.ChartGroupNativeProbe
public import DCH.Hull.ChartGroupNativeWalk
import Mathlib.Tactic

/-! The search hands the original root and the first non-full header
to the carry, clears the promotion stack and exposes the incoming root. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

variable {m k : Rows 6} {e : RecordFields.Extra 3}
  {s : Group.Mem} {p : Slot.Payload}

open Kinetic.Tournament
variable {h j : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}

open Arena (front)
variable {js : List ℕ} {events : List (Outer.Birth rep)} {stop_ history : Word}

theorem setup_runs (s : Registers) (here : s.reg 11=front ids .nil)
    (stop : s.reg 10=front js .nil) :
    ∃t : Registers,(setup.code 11).Runs s t 17 s.size ∧ t.heap=s.heap ∧
      At t ids (front js .nil) ∧ t.reg 4=s.reg 22 ∧ t.reg 23=.nil := by
  let u := (((((s.put 12 (s.reg 11)).put 20 (s.reg 10)).put 4 (s.reg 22)).put 5 .nil).put
    6 .nil).put 23 .nil
  have ev : setup.exec s=some (marked u) := by
    simp [setup,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,u,mark_ok]
  refine ⟨marked u,(setup.sound 11 ev).1,rfl,⟨here,stop,rfl,?_⟩,rfl,rfl⟩
  rw [←here,←stop];rfl

theorem search_runs (s : Registers) {n : ℕ} (addr : Route h → ℕ)
    (bs : Buckets (Route h)) (tab : Blocks.Table addr m ids bs)
    (old : Over m s.heap) (head : s.reg 10=front ids .nil)
    (level : Header.Level (s.reg 5) j) (big : 256≤j)
    (bound : 48*(j+1)+10*(plan (degree j) bs).levels+19≤n) :
    ∃t,search.Runs s t (n+18) s.size ∧ t.heap=s.heap ∧
      At t ids (front (ids.drop (plan (degree j) bs).levels) .nil) ∧
      t.reg 4=s.reg 22 ∧ t.reg 23=.nil := by
  obtain ⟨u,run_,same,keep,here,stop⟩ := prepare_probe s addr bs tab old head level big bound
  obtain ⟨t,setup_,heap,at_,call,empty⟩ := setup_runs u here stop
  exact ⟨t,(Routine.seq_runs 11 run_ setup_).mono (by omega)
    (max_le le_rfl run_.output_size),heap.trans same,at_,call.trans keep,empty⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
