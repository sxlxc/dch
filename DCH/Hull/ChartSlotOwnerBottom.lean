module

public import DCH.Hull.ChartSlotOwnerInsert
import Mathlib.Tactic

/-! At rank zero a slot was created by a singleton call. Arbitrary interleaved erasures only shrink its line set. This test remains valid for points in a common vertical column. -/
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

def Bottom (f : Head rep h) := ∀u∈f.ranks.headD [],(f.blocks.get u).lines.card≤1

theorem Bottom.add (f : Head rep h) (p : Point) (z : Insertion rep h) (g : ℕ)
    (raw : (f.insert hs g p).ret=some z) (nd : (f.ranks.flatten++f.free).Nodup)
    (old : Bottom f) : Bottom z.head := by
  obtain ⟨r,chosen⟩ := Slot.choice f p z raw
  have rows := head_insert_blocks hs f g p z raw nd
  rw [chosen.ranks,flatten_finish,List.map_cons] at rows
  have prior := List.map_inj_left.mp (List.cons.inj rows).2
  intro u mem
  rw [chosen.ranks] at mem
  have one : ((BlockState.primary hs).singleton p).ret.lines={p} :=
    (BlockState.primary hs).leaf_set p
  have fill := chosen.payload
  unfold Bottom at old
  cases ranks : f.ranks with
  | nil =>
    simp [ranks,plan,Plan.finish] at mem
    subst u;rw [fill,ranks,readJournal,one];simp
  | cons b bs =>
    by_cases lt : b.length+1<g
    · simp only [ranks,plan,ite_eq_left lt,Plan.finish,List.replicate_zero,List.nil_append,
        List.headD_cons,List.mem_cons] at mem
      rcases mem with rfl|m
      · rw [fill,ranks,readJournal,ite_eq_left lt,one];simp
      rw [prior u (by simp [ranks,plan,lt,m])]
      exact old _ (by simpa [ranks] using m)
    · simp [ranks,plan,lt,Plan.finish,List.replicate_succ] at mem

theorem Bottom.history {U : Type} {E : ℕ→ℕ} {A : Instance U E} {point tag}
    {s : Dynamic hs A hp point tag j} {ps n cs time prim}
    (tr : Dynamic.CostTrace s ps n cs time prim) : Bottom s.outer.epoch.head := by
  induction tr with
  | start => intro u h;exact (List.not_mem_nil h).elim
  | @add a ps n cs time prim prior p big room fresh_ ticket ih =>
    let z := a.outer.add p big room fresh_
    obtain ⟨raw,head,_⟩ := add_origin hs a.outer.store (degree j) (rankBudget j) p z.data z.returned
    have eq : z.data.primary.head=z.after.epoch.head :=
      head.trans (congrArg Catalog.Store.head z.updated)
    change Bottom z.after.epoch.head
    rw [←eq]
    exact Bottom.add a.outer.epoch.head p _ (degree j) raw a.outer.epoch.valid.1.distinct ih
  | @erase a ps n cs time prim prior i cell lookup alive big mon ih =>
    let z := a.outer.erase i cell lookup alive big mon
    change Bottom z.after.epoch.head
    intro u hu
    rw [z.ranks] at hu
    rw [z.blocks];split
    next eq =>
      subst u;exact (Finset.card_le_card (Finset.erase_subset ..)).trans (ih _ hu)
    next => exact ih _ hu

def rankZero (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live) : Prop :=
  Slot.target v p live∈v.data.frame.epoch.head.ranks.headD []

theorem leaf_lines (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live)
    (bottom : rankZero v p live) :
    (v.data.frame.epoch.head.blocks.get (Slot.target v p live)).lines={p} := by
  obtain ⟨s,_,_,_,_,_,frame,tr,_⟩ := v.data.history
  have cap := Bottom.history tr.plain
  rw [frame] at cap
  have here := target_member v p live
  apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr here)
    (by simpa using cap _ bottom) |>.symm

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
