module

public import DCH.Hull.ChartGroupWriterSafe
import Mathlib.Tactic

/-! Both streams, one charge per promotion and two units for the singleton fit the primary clock. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
open PointerMachine HeapFrame Parametric Kinetic IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Slot.Primary (Reg Work Program)
open BucketMemory.Native.Historical (Preserves SideAt)
open Sentinels.Symbolic.RecordKeys (Row Key)
open Buckets (Config PairAt)
open scoped Classical

variable {m k frame z : Rows 6} {s t u : Work} {d : JoinDelete.Physical.Directory}
  {H : Rows 9} {mate : ℕ → ℕ} {i j a b : ℕ} {v : Fin 6 → Word} {c : Config} {fb : Row}
  {p r : Point} {ps xs ys : List Point} {w w' : Word} {ids : List ℕ} {xs' : List ℕ}

open Outer Catalog Kinetic.Tournament
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {S : Finset Point} {h : ℕ} {tab : Slot.Table h} {js : List ℕ}
  {cache : Cache (Block rep) h} {rs : List (Route h)} {seed out : Block rep}
  {event : Birth rep} {events : List (Birth rep)} {ch : Native.Change} {changes : List Native.Change}

def volume (c : Native.Change) := c.1.length+c.2.length+1

theorem journal_volume (hs : Merger.Spec op rep φ C) (g lev : ℕ) (c : Cache (Block rep) h)
    (x : Block rep) (rows : Buckets (Route h)) :
    let z := (readJournal hs g lev c x rows).result
    ((z.steps.map Native.changeOf).map volume).sum ≤ z.work := by
  induction rows generalizing lev x with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    by_cases small : b.length+1<g
    · simp only [readJournal,ite_eq_left small,List.map_nil,List.sum_nil];exact Nat.zero_le _
    let src := x::b.map c.get
    let jn := group (BlockState.primary hs) src
    have old := Native.streams_work src
    have new_ := Native.stream_work jn.ret
    have tail := ih (lev+1) jn.ret
    dsimp only at tail
    simp only [readJournal,ite_eq_right small,List.map_cons,List.sum_cons,volume,Native.changeOf]
    dsimp only [jn,src] at tail old new_
    omega

theorem queue_volume (v : Tagged hs hp j) (p : Point) (big room fresh_) :
    let job := Journal.emitAdd v p big room fresh_
    let step := v.data.frame.add p big room fresh_
    ((Native.added p step.data.primary.births).map volume).sum ≤ job.primary+2 := by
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
  rw [choice.births,Native.added,List.map_cons,List.sum_cons,Nat.add_comm]
  exact Nat.add_le_add_right ((journal_volume hs g 0 f.blocks leaf f.ranks).trans (sub.trans
    (Slot.primary_time hs v.data.frame.store g (rankBudget j) p))) 2

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
