module

public import DCH.Hull.ChartEpochTicketCleanSettlement
import Mathlib.Tactic

/-! Count postponed points across all active ranks. Inactive slots have no value in this sum. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

variable {scope : Option (Finset ℕ)}

open Slot.Primary.Lift
open Buckets (Config)
open Buckets.Lines (Bench)
variable {W : Epoch.Registry.Wiring K} {a : State hs hp j} {cr : ℕ}
  {s t : Memory K 6} {h frame : Rows 6} {p : Point}


variable {Z : Bank P.wiring} {m : Store K 6}


open Buckets.Lines (Outside Contacts)
open Epoch.Group
variable {full : Bench} {after : Rows 6}


variable {cmd : SCall} {cs : List SCall} {links : Buckets.Lines.Links}
  {G : Driver K} {Y : Bank W} {idx : IndexState hp}

open Buckets (Fleet)
open IntervalTree.BucketMemory.Native (Joint Aligned Transition roomPeak roomCost)
open IntervalTree.BucketMemory (Valid Distinct)
variable {c : Config} {i l : ℕ} {f g : Fleet} {k : Rows 6} {r : Driver.Row}

open Buckets.Lines (Restored SeparateAt Returned Intact)
open BucketMemory.Native.Historical (Preserves)
variable {td : TicketTree.Directory} {xs : List ℕ}
  {w book z newBook outer inner : Rows 6}
  {H M : Rows 9} {mate next : ℕ→ℕ} {fb : Option FallbackRow} {A : ArchiveRows}
open JoinDelete (inputsAt)
variable {dir : JoinDelete.Physical.Directory} {table : Slot.Table (epochHeight j)}
  {ids : List ℕ} {x : Rows 6} {name : Point → ℕ}

open Slot.Primary
open SingletonEdit.Join (potential)
variable {big : 256≤j} {live : p∈a.data.live}


open Grove.Upward
open JoinDelete.ReplyPath (remaining)
variable {n price : ℕ} {ys : List (Finset Point)} {u : Memory K 6}


open Grove (Archived ArchivedForest)
open Grove.Cleanup (Bill)
variable {past : Archived rep j}

open Grove (Postponed tombstones)
variable {nextPast : Archived rep j} {r' : Outer.Block rep} {b : Bill} {bs : List Bill}

def outstanding (a : State hs hp j) (past : Archived rep j) :=
  ∑i ∈ a.data.frame.epoch.head.ranks.flatten.toFinset,(tombstones a past i).card

theorem outstanding_change (big : 256≤j) (start : Postponed a past) (p : Point)
    (live : p∈a.data.live) (same : ∀i,i≠Slot.target a p live → nextPast i=past i) :
    let i := Slot.target a p live
    let b := (a.erase p big live).ret
    outstanding b nextPast+(tombstones a past i).card =
      outstanding a past+(tombstones b nextPast i).card := by
  let i := Slot.target a p live
  let b := (a.erase p big live).ret
  let slots := a.data.frame.epoch.head.ranks.flatten.toFinset
  have mem : i∈slots := List.mem_toFinset.mpr (Slot.target_active a p live)
  have eq : ∑u ∈ slots.erase i,(tombstones b nextPast u).card =
      ∑u ∈ slots.erase i,(tombstones a past u).card := by
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨ne,old⟩ := Finset.mem_erase.mp hu
    have miss : p∉(past u).lines := fun h => Finset.disjoint_left.mp
      (start.apart u (List.mem_toFinset.mp old) i (Slot.target_active a p live) ne) h (start.current live)
    apply congrArg Finset.card
    unfold tombstones b
    rw [same u ne,erased_live]
    ext q
    simp only [Finset.mem_sdiff,Finset.mem_erase]
    grind
  have before := Finset.sum_erase_add (f:=fun u => (tombstones a past u).card) _ mem
  have after_ := Finset.sum_erase_add (f:=fun u => (tombstones b nextPast u).card) _ mem
  dsimp only
  unfold outstanding
  rw [(Slot.erase_order a p big live).1]
  change (∑u ∈ slots,(tombstones b nextPast u).card)+(tombstones a past i).card =
    (∑u ∈ slots,(tombstones a past u).card)+(tombstones b nextPast i).card
  omega

theorem outstanding_hidden (big : 256≤j) (start : Postponed a past)
    (p : Point) (live : p∈a.data.live) :
    outstanding (a.erase p big live).ret past=outstanding a past+1 := by
  have delta := outstanding_change big start p live (nextPast:=past) (fun _ _ => rfl)
  let i := Slot.target a p live
  have eq : tombstones (a.erase p big live).ret past i=Insert.insert p (tombstones a past i) := by
    unfold tombstones
    rw [erased_live]
    have h : p∈(past i).lines := start.current live
    ext q
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
    grind
  have out : p∉tombstones a past i := fun h => (Finset.mem_sdiff.mp h).2 live
  dsimp only at delta
  rw [eq,Finset.card_insert_of_notMem out] at delta
  unfold i at delta
  omega

theorem outstanding_removed (big : 256≤j) (start : Postponed a past)
    (p : Point) (live : p∈a.data.live)
    (sub : r'.lines⊆(past (Slot.target a p live)).lines.erase p)
    (count : (r'.lines \ a.data.live).card+n=(tombstones a past (Slot.target a p live)).card) :
    outstanding (a.erase p big live).ret (Function.update past (Slot.target a p live) r')+n=
      outstanding a past := by
  let i := Slot.target a p live
  have delta := outstanding_change big start p live (nextPast:=Function.update past i r')
    (fun _ h => Function.update_of_ne h _ _)
  have eq : tombstones (a.erase p big live).ret (Function.update past i r') i=
      r'.lines \ a.data.live := by
    unfold tombstones
    rw [erased_live,Function.update_self]
    have h : p∉r'.lines := fun h => (Finset.mem_erase.mp (sub h)).1 rfl
    ext q
    simp only [Finset.mem_sdiff,Finset.mem_erase]
    grind
  dsimp only at delta
  rw [eq] at delta
  unfold i at delta
  omega

theorem Settlement.released (msg : Settlement a past p live r' b bs) (big : 256≤j) :
    outstanding (a.erase p big live).ret (Function.update past (Slot.target a p live) r')+
      bs.length=outstanding a past :=
  outstanding_removed big msg.before p live msg.subset msg.tally

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
