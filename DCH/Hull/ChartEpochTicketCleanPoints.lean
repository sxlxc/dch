module

public import DCH.Hull.ChartEpochTicketCleanCount
public import DCH.Hull.ChartSlotArchiveCarry
import Mathlib.Tactic

/-! Identify the outstanding count with an actual set of deleted points. -/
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

def pendingPoints (a : State hs hp j) (past : Archived rep j) :=
  a.data.frame.epoch.head.ranks.flatten.toFinset.biUnion (tombstones a past)

theorem pending_count (ok : Postponed a past) :
    (pendingPoints a past).card=outstanding a past := by
  apply Finset.card_biUnion
  intro i hi k hk ne
  have apart := ok.apart i (List.mem_toFinset.mp hi) k (List.mem_toFinset.mp hk) ne
  exact apart.mono (Finset.sdiff_subset ..) (Finset.sdiff_subset ..)

theorem pending_below (ok : Postponed a past) (h : q∈pendingPoints a past) :
    q∈upperClosure a.data.live := by
  obtain ⟨i,hi,hq⟩ := Finset.mem_biUnion.mp h
  have sub : upperVertices (past i).lines⊆a.data.live := by
    intro p h
    have hp := mem_upperChain.mpr h
    rw [←ok.hull i (List.mem_toFinset.mp hi)] at hp
    exact Owner.member (r:=i) hp
  apply upperClosure_mono sub
  rw [upperClosure_upperVertices]
  exact subset_upperClosure _ (Finset.mem_sdiff.mp hq).1

open Grove.Historical (Fresh selected promoted retired promoted_data retired_active)

theorem pending_iff : q∈pendingPoints a past ↔ q∉a.data.live ∧
    ∃i∈a.data.frame.epoch.head.ranks.flatten,q∈(past i).lines := by
  simp only [pendingPoints,Finset.mem_biUnion,List.mem_toFinset,tombstones,Finset.mem_sdiff]
  exact ⟨fun ⟨i,hi,hq,h⟩ => ⟨h,i,hi,hq⟩,fun ⟨h,i,hi,hq⟩ => ⟨i,hi,hq,h⟩⟩

theorem pending_add {u : Blocks.Work} (state : Blocks.State a table ids u x)
    (ok : Postponed a past) (new_ : Fresh a past p) (big room fresh_) :
    pendingPoints (a.add p big room fresh_).ret
      (Grove.Historical.after a past p big room fresh_)=pendingPoints a past := by
  let b := (a.add p big room fresh_).ret
  let r := selected a p big room fresh_
  let cur := Function.update past r (promoted a past p)
  let f := a.data.frame.epoch.head
  let carry := plan (degree j) f.ranks
  have shape : b.data.frame.epoch.head.ranks.flatten=r::(carry.first++carry.tail.flatten) := by
    rw [show b.data.frame.epoch.head.ranks=carry.finish r from
      (Slot.tagged_choice a p big room fresh_).choose_spec.2.2.1,flatten_finish]
  have prev : a.data.frame.epoch.head.ranks.flatten=retired a++(carry.first++carry.tail.flatten) := by
    rw [plan_partition (degree j),List.append_assoc];rfl
  have off : r∉carry.first++carry.tail.flatten := by
    have h : b.data.frame.epoch.head.ranks.flatten.Nodup :=
      (List.nodup_append.mp b.data.frame.epoch.valid.1.distinct).1
    rw [shape] at h
    exact (List.nodup_cons.mp h).1
  have fresh : b.data.live=Insert.insert p a.data.live := (a.data.frame.add p big room fresh_).geometry
  have created := (promoted_data state big ok new_).1
  change pendingPoints b cur=_
  ext q
  rw [pending_iff,pending_iff,fresh,Finset.mem_insert,shape,prev]
  constructor
  · rintro ⟨miss,i,hi,hq⟩
    refine ⟨fun h => miss (.inr h),?_⟩
    rcases List.mem_cons.mp hi with hi|hi
    · subst i
      rw [show cur r=promoted a past p from Function.update_self ..] at hq
      obtain ⟨k,hk,h⟩ := ((created q).mp hq).resolve_left (fun e => miss (.inl e))
      exact ⟨k,List.mem_append_left _ hk,h⟩
    have ne : i≠r := fun e => off (e ▸ hi)
    rw [show cur i=past i from Function.update_of_ne ne ..] at hq
    exact ⟨i,List.mem_append_right _ hi,hq⟩
  rintro ⟨miss,i,hi,hq⟩
  have hi' := hi
  rw [←prev] at hi'
  refine ⟨not_or.mpr ⟨fun e => new_ _ hi' (e ▸ hq),miss⟩,?_⟩
  rcases List.mem_append.mp hi with hi|hi
  · refine ⟨r,List.mem_cons_self,?_⟩
    rw [show cur r=promoted a past p from Function.update_self ..]
    exact (created q).mpr (.inr ⟨i,hi,hq⟩)
  have ne : i≠r := fun e => off (e ▸ hi)
  exact ⟨i,List.mem_cons_of_mem _ hi,by rw [show cur i=past i from Function.update_of_ne ne ..];exact hq⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
