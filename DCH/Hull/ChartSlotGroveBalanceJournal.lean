module

public import DCH.Hull.ChartSlotGroveBalanceWeight
import Mathlib.Tactic

/-! The journal for a legal insertion schedules each batch of joins on equal-weight blocks. -/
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

namespace Balance
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}



def EvenInputs (e : Outer.Birth rep) := ∃n,∀x∈e.inputs,x.weight=n

theorem journal_inputs {rank g n : ℕ} {bs : List (List (Block rep))}
    (ready : Levelled BlockState.Store.weight g n bs) (same : seed.weight=n) :
    ∀e∈(Outer.journal hs g rank seed bs).steps,EvenInputs e := by
  induction bs generalizing seed n rank with
  | nil => simp [Outer.journal]
  | cons b bs ih =>
    obtain ⟨first,cap,tail⟩ := ready
    rw [Outer.journal]
    split
    · exact fun e h => (List.not_mem_nil h).elim
    intro e he
    rcases List.mem_cons.mp he with rfl|mem
    · refine ⟨n,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact same
      exact first x h
    have joined := group_mass (P:=BlockState.primary hs) (x:=seed) (b:=b) (g:=g)
      same (by omega) first
    exact ih (rank:=rank+1) tail joined e mem

theorem births (v : Tagged hs hp j) (p : Point) (big room fresh) :
    ∀e∈(v.data.frame.add p big room fresh).data.primary.births,EvenInputs e := by
  obtain ⟨r,chosen,_⟩ := Slot.tagged_choice v p big room fresh
  rw [chosen.births,(readJournal_ok hs _ _ _ _ _).2.2.1]
  exact journal_inputs (uniform v) ((BlockState.primary hs).leaf_weight p)

end Balance
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
