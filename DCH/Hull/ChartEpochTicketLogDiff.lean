module

public import DCH.Hull.ChartEpochTicketCleanPoints
public import DCH.Hull.ChartEpochTicketLogCycle
import Mathlib.Tactic

/-! The log describes exactly the change in the pending set, including empty and hidden cases. -/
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

open Slot.Primary.Grove (Postponed tombstones)
variable {R : Finset Point} {q : Point}

variable {block : Outer.Block rep}

theorem hidden_pending (old : Postponed a past) (big : 256≤j) (live : p∈a.data.live) :
    pendingPoints (a.erase p big live).ret past=Insert.insert p (pendingPoints a past) := by
  ext q
  rw [pending_iff,Finset.mem_insert,pending_iff,(Slot.erase_order a p big live).1,erased_live]
  have hit : ∃i∈a.data.frame.epoch.head.ranks.flatten,p∈(past i).lines :=
    ⟨_,Slot.target_active a p live,old.current live⟩
  rw [Finset.mem_erase]
  by_cases h : q=p
  · subst q;simpa using hit
  simp [h]

theorem visible_pending (old : Postponed a past) (big : 256≤j) (live : p∈a.data.live)
    (sub : block.lines⊆(past (Slot.target a p live)).lines.erase p) :
    let prior := pendingPoints a past
    let curr := pendingPoints (a.erase p big live).ret (Function.update past (Slot.target a p live) block)
    curr⊆prior ∧ prior \ curr ⊆ (past (Slot.target a p live)).lines.erase p \ block.lines := by
  let target := Slot.target a p live
  let fresh := Function.update past target block
  have at_ := Slot.target_active a p live
  constructor
  · intro q h
    rw [pending_iff,(Slot.erase_order a p big live).1,erased_live] at h
    obtain ⟨off,i,hi,was⟩ := h
    have data : q≠p ∧ q∈(past i).lines := by
      by_cases eq : i=target
      · subst i
        rw [Function.update_self] at was
        exact Finset.mem_erase.mp (sub was)
      rw [Function.update_of_ne eq] at was
      exact ⟨fun same => Finset.disjoint_left.mp (old.apart _ hi _ at_ eq)
        (same ▸ was) (old.current live),was⟩
    exact pending_iff.mpr ⟨fun m => off (Finset.mem_erase.mpr ⟨data.1,m⟩),i,hi,data.2⟩
  intro q h
  obtain ⟨h,miss⟩ := Finset.mem_sdiff.mp h
  obtain ⟨off,i,hi,was⟩ := pending_iff.mp h
  have never (k) (hk : k∈a.data.frame.epoch.head.ranks.flatten) : q∉(fresh k).lines := by
    intro hq
    apply miss
    rw [pending_iff,(Slot.erase_order a p big live).1,erased_live]
    exact ⟨fun h => off (Finset.mem_erase.mp h).2,k,hk,hq⟩
  have absent := never i hi
  unfold fresh at absent
  by_cases eq : i=target
  · subst i
    rw [Function.update_self] at absent
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun eq => off (eq.symm ▸ live),was⟩,absent⟩
  rw [Function.update_of_ne eq] at absent
  exact (absent was).elim

theorem leaf_pending (old : Postponed a past) (big : 256≤j) (low : Owner.rankZero a p live) :
    pendingPoints (a.erase p big live).ret (Owner.retireArchive a past p big live)=pendingPoints a past := by
  have at_ := Slot.target_active a p live
  have size := (past (Slot.target a p live)).fit
  rw [←old.mass _ at_,(Owner.bottom_mass a).low _ low] at size
  have nil_ : (past (Slot.target a p live)).lines.erase p=∅ := by
    have count := Finset.card_erase_add_one (old.current live)
    exact Finset.card_eq_zero.mp (by omega)
  obtain ⟨sub,left⟩ := visible_pending
    (block:=(a.erase p big live).ret.data.frame.epoch.head.blocks.get (Slot.target a p live))
    old big live (by rw [Owner.bottom_empty a p big live low]; exact Finset.empty_subset _)
  refine Finset.Subset.antisymm sub ?_
  intro q h
  by_contra miss
  have removed := left (Finset.mem_sdiff.mpr ⟨h,miss⟩)
  exact Finset.notMem_empty _ (nil_ ▸ (Finset.mem_sdiff.mp removed).1)

theorem Settlement.pending_diff {b : Bill} {bs : List Bill}
    (call : Settlement a past p live block b bs) (big : 256≤j)
    (log_ : Taken past a p live block bs)
    (post : Postponed (a.erase p big live).ret (Function.update past (Slot.target a p live) block)) :
    let prior := pendingPoints a past
    let curr := pendingPoints (a.erase p big live).ret (Function.update past (Slot.target a p live) block)
    let ps := (bs.map Bill.point).reverse
    ps.Nodup ∧ ps.toFinset=prior \ curr ∧ curr=prior \ ps.toFinset := by
  let prior := pendingPoints a past
  let curr := pendingPoints (a.erase p big live).ret (Function.update past (Slot.target a p live) block)
  let ps := (bs.map Bill.point).reverse
  have unique : ps.Nodup := List.nodup_reverse.mpr log_.1
  obtain ⟨sub,left⟩ := visible_pending call.before big live call.subset
  have removed : prior \ curr⊆ps.toFinset := by
    unfold ps
    rw [List.toFinset_reverse,log_.2]
    exact left
  have eq : prior \ curr=ps.toFinset := by
    apply Finset.eq_of_subset_of_card_le removed
    rw [Finset.card_sdiff_of_subset sub,List.toFinset_card_of_nodup unique]
    have len : ps.length=bs.length := by simp [ps]
    rw [len,pending_count post,pending_count call.before,←call.released big]
    omega
  exact ⟨unique,eq.symm,by rw [←eq];ext q;simp only [Finset.mem_sdiff];exact
    ⟨fun h => ⟨sub h,fun a => a.2 h⟩,fun h => by by_contra miss; exact h.2 ⟨h.1,miss⟩⟩⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
