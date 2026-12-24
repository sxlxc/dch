module

public import DCH.Hull.ChartGroupNativeMeaning
import Mathlib.Tactic

/-! Identify the complete publication list with the actual tagged insertion, including the leading singleton. -/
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

open Merger.Physical (Cell Chain head)
open Outer
variable {ps qs acc : List Point} {pt : Point} {s t u : Registers} {w' : Word}

variable {cs : List Change} {c : Change} {after_ : Word}

open Catalog IntervalTree
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {db : Slot.Table (epochHeight j)}

def added (p : Point) (es : List (Birth rep)) : List Change := ([],[p])::es.map changeOf

theorem queue_meaning (v : Tagged hs hp j) (p : Point) (big room fresh_) :
    let b := (v.add p big room fresh_).ret
    let job := Journal.emitAdd v p big room fresh_
    let step := v.data.frame.add p big room fresh_
    (added p step.data.primary.births).map (asCall (rankBudget j) b.book.tag)=job.journal.ret := by
  let step := v.data.frame.add p big room fresh_
  let tag := (v.add p big room fresh_).ret.book.tag
  let table := v.data.frame.store
  let one := (Catalog.build table.fresh (rankBudget j) [p]).ret
  have pos : 0<rankBudget j := Nat.add_pos_left (by decide) _
  obtain ⟨_,_,seed_,issued,_⟩ :=
    add_origin hs table (degree j) (rankBudget j) p step.data step.returned
  have mat := step.reports
  rw [issued] at mat
  have rest := publication_calls (rankBudget j) pos tag table.chunks one.next one.tree
    table.head.ranks step.data.primary.births mat
  change (added p step.data.primary.births).map (asCall (rankBudget j) tag)=
    (step.data.emit tag).ret
  rw [(step.data.emit_ok tag).1,Added.symbolic,issued,seed_,rest]
  unfold symbolicReports
  rw [shape _ _ pos];rfl

theorem queue_price (v : Tagged hs hp j) (p : Point) (big room fresh_) :
    let job := Journal.emitAdd v p big room fresh_
    let step := v.data.frame.add p big room fresh_
    (step.data.primary.births.map bill).sum ≤ job.primary := by
  let f := v.data.frame.epoch.head
  let g := degree j
  let leaf := ((BlockState.primary hs).singleton p).ret
  let q := readJournal hs g 0 f.blocks leaf f.ranks
  have sub : q.result.work≤(f.insert hs g p).time := by
    unfold Head.insert
    dsimp only
    split <;> dsimp only [q,leaf] <;> omega
  obtain ⟨_,choice,_⟩ := Slot.tagged_choice v p big room fresh_
  dsimp only
  rw [choice.births]
  exact (journal_work hs g 0 f.blocks leaf f.ranks).trans (sub.trans
    (Slot.primary_time hs v.data.frame.store g (rankBudget j) p))

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
