module

public import DCH.Hull.ChartSlotOwnerStep
import Mathlib.Tactic

/-! Traverse only the promoted block upper chain. This operation uses no allocation or search outside the release arena and incumbent origin rows. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

theorem walk (s : Desk) (ok : Layout book w frame s) (on_ : Guard s)
    (src : Writer.Points c w (s.reg 0) ps)
    (all_ : ∀p∈ps,Origin c g frame p ∧ g p∈book) :
    ∃t k,paintAll.Runs s t (17*ps.length+1) s.size ∧ Layout k w frame t ∧
      Redirect g ps (s.reg 8) book k ∧ Held s t := by
  induction ps generalizing s book with
  | nil =>
    have stop : test.target s=some false := by rw [on_.2,show s.reg 0=.nil from src];rfl
    exact ⟨s,book,Routine.while_done stop,ok,Redirect.start ..,fun _ _ => rfl⟩
  | cons p ps ih =>
    have go : test.target s=some true := by
      obtain ⟨_,_,_,_,_,ptr,_⟩ := src
      rw [on_.2,ptr];rfl
    obtain ⟨addr,here⟩ := all_ p List.mem_cons_self
    obtain ⟨u,row,run,after,rd,held,guard_,tail⟩ := paint_runs s ok on_ src addr here
    obtain ⟨t,k,loop,done_,edited,same⟩ := ih u after guard_ tail
      (fun q m => let ⟨loc,hit⟩ := all_ q (List.mem_cons_of_mem _ m)
                  ⟨loc,Finmap.mem_insert.mpr (.inr hit)⟩)
    rw [held 8 (by decide)] at edited
    have full := Routine.while_step (reg:=0) go run loop
    have := run.output_size
    rw [List.length_cons]
    exact ⟨t,k,full.mono (by omega) (by omega),done_,Redirect.prepend rd edited,held.trans same⟩

def Loaded (c : Config) (w : Rows 6) (slot : Word) (ps : List Point) : Prop :=
  ∃i u,slot=.ptr i ∧ w.lookup i=some u ∧ Writer.Source c w (u 2) ps

theorem redirect_runs (s : Desk) (ok : Layout book w frame s)
    (src : Loaded c w (s.reg 8) ps)
    (all_ : ∀p∈ps,Origin c g frame p ∧ g p∈book) :
    ∃t k,redirect.Runs s t (17*ps.length+11) s.size ∧ Layout k w frame t ∧
      Redirect g ps (s.reg 8) book k ∧ Held s t := by
  obtain ⟨i,u,ptr,rd,j,r,root,read_,points,_⟩ := src
  let a := (s.put 0 (r 1)).put 3 .nil
  have ev : (ops [.read 8 2 0,.read 0 1 0,.assignment (.clear 3)]).exec s=some a := by
    simp [ops,Script.exec,Atom.exec,Assignment.eval,Store.put,ptr,ok.saved rd,root,
      ok.saved read_,a]
  obtain ⟨test_,guard_⟩ := marked_exec a rfl
  have start : setup.exec s=some (marked a) := by rw [setup,Script.exec,ev];exact test_
  have keep : Held s (marked a) := by
    intro j hj
    have ne (i : Fin 37) (lt : i.val<4) : j≠i := fun eq => Nat.not_lt_of_ge hj (eq.symm ▸ lt)
    simp [a,marked,Store.put,Function.update_of_ne (ne 0 (by decide)),
      Function.update_of_ne (ne 3 (by decide)),Function.update_of_ne (ne 2 (by decide))]
  obtain ⟨t,k,run,done_,post,held⟩ := walk (marked a) ⟨ok.heap,ok.apart,ok.dis⟩ guard_ points all_
  have both := Routine.seq_runs 0 (setup.sound 0 start).1 run
  have fee : Script.cost setup=9 := rfl
  exact ⟨t,k,both.mono (by omega) (max_le le_rfl le_rfl),done_,post,keep.trans held⟩

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
