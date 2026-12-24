module

public import DCH.Hull.ChartRankLocate
public import DCH.Parametric.TaggedKernel
import Mathlib.Tactic

/-! Run the native rank selection from the clock of either tagged
epoch. The returned boundary is the one used by its actual insertion. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

variable {j K : ℕ}

open Arena (front back)
open Kinetic.Tournament
variable {h g : ℕ} {addr : Route h → ℕ}
  {ids : List ℕ} {s t : Mem} {bs : Buckets (Route h)} {m k frame : Rows 6}

open Outer Catalog

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}

def selection (a : Tagged hs hp j) (p : Point) :=
  let f := a.data.frame.epoch.head
  let leaf := ((BlockState.primary hs).singleton p).ret
  (readJournal hs (degree j) 0 f.blocks leaf f.ranks).selection

theorem selection_eq (a : Tagged hs hp j) (p : Point) :
    selection a p=plan (degree j) a.data.frame.epoch.head.ranks :=
  (readJournal_ok ..).1

theorem selection_cost (a : Tagged hs hp j) (p : Point) (big : 256≤j) :
    48*(j+1)+10*(selection a p).levels+19≤88*(j+1) := by
  let e := a.data.frame.epoch
  have history : e.head.ranks.map List.length=DCH.Blocks.schedule (degree j) e.count :=
    e.valid.2.1.1
  have bound := (epoch_blocks big e.capacity).2.1
  rw [←history,List.length_map] at bound
  have rank : e.head.ranks.length≤4*j :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans bound
  rw [selection_eq]
  have lim := (levels_le (degree j) e.head.ranks).trans rank
  change 48*(j+1)+10*(plan (degree j) e.head.ranks).levels+19≤_
  omega

theorem select_runs (a : Tagged hs hp j) (p : Point) (big : 256≤j) (s : Mem)
    (union : s.heap=m ∪ frame) {addr : Route (epochHeight j) → ℕ}
    (tab : Table addr m ids a.data.frame.epoch.head.ranks)
    (head : s.reg 10=front ids .nil) (level : Header.Level (s.reg 5) j) :
    ∃t,locate.Runs s t (88*(j+1)) s.size ∧ t.heap=s.heap ∧ Cut t ids (selection a p).levels j := by
  have tab' : Table addr s.heap ids a.data.frame.epoch.head.ranks := by
    rw [union]
    generalize a.data.frame.epoch.head.ranks=bs at tab ⊢
    clear head
    induction tab with
    | empty => exact .empty
    | cons row _ ih =>
      obtain ⟨r,rd,data⟩ := row
      exact .cons ⟨r,(Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd)).trans rd,data⟩ ih
  obtain ⟨t,run,heap,cut⟩ := locate_runs s tab' head level big
  have pay := selection_cost a p big
  rw [selection_eq] at pay ⊢
  exact ⟨t,run.mono pay le_rfl,heap,cut⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
