module

public import DCH.Hull.ChartSlotGroveExecute
public import DCH.Hull.ChartSlotGroveDeferred
import Mathlib.Tactic

/-! Reinterpret the scheduled joins over the archived, pairwise disjoint inputs. This proof cache never runs on the machine. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open Lift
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


namespace Historical
variable {past : Archived rep j} {v : Tagged hs hp j} {p : Point}

/-- A point new to the archived forest cannot alias a stale occurrence. -/
def Fresh (v : Tagged hs hp j) (past : Archived rep j) (p : Point) :=
  ∀i∈v.data.frame.epoch.head.ranks.flatten,p∉(past i).lines

theorem Fresh.live (fresh : Fresh v past p) (ok : Postponed v past) :
    p∉v.data.live := fun hi => fresh _ (Slot.target_active _ _ hi) (ok.current hi)

def image (v : Tagged hs hp j) (past : Archived rep j) :=
  let f := v.data.frame.epoch.head
  (f.blocks.install past f.ranks.flatten).ret

theorem image_at {i : Route (epochHeight j)} (hi : i∈v.data.frame.epoch.head.ranks.flatten) :
    (image v past).get i=past i :=
  ((v.data.frame.epoch.head.blocks.install_spec past _).1 i).trans (ite_eq_left hi)

theorem separate (ok : Postponed v past) (fresh : Fresh v past p) :
    let P := BlockState.primary hs
    Apart P ((P.singleton p).ret::(rankData (image v past).get v.data.frame.epoch.head.ranks).flatten) := by
  rw [flatten_rank]
  apply List.pairwise_cons.mpr
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    rw [image_at hi,(BlockState.primary hs).leaf_set]
    exact Finset.disjoint_singleton_left.mpr (fresh _ hi)
  apply List.pairwise_map.mpr
  have unique : v.data.frame.epoch.head.ranks.flatten.Nodup :=
    (List.nodup_append.mp v.data.frame.epoch.valid.1.distinct).1
  apply List.Pairwise.imp_of_mem _ unique
  intro i k hi hk diff
  rw [image_at hi,image_at hk]
  exact ok.apart i hi k hk diff

open Lift.Balance
private theorem level {α : Type} {K : Type} {f g : α → K} {weight : K → ℕ}
    {n l : ℕ} {bs : List (List α)} (old : Levelled weight l n (rankData f bs))
    (same : ∀i∈bs.flatten,weight (f i)=weight (g i)) : Levelled weight l n (rankData g bs) := by
  induction bs generalizing n with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨first,lim,rest⟩ := old
    rw [List.flatten_cons] at same
    refine ⟨?_,by simpa using lim,ih rest fun i hi => same i (List.mem_append_right _ hi)⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    rw [←same i (List.mem_append_left _ hi)]
    exact first _ (List.mem_map_of_mem hi)

def journal (v : Tagged hs hp j) (past : Archived rep j) (p : Point) :=
  readJournal hs (degree j) 0 (image v past) ((BlockState.primary hs).singleton p).ret
    v.data.frame.epoch.head.ranks

theorem balanced (ok : Postponed v past) (p : Point) :
    ∀e∈(journal v past p).result.steps,EvenInputs e := by
  unfold journal
  rw [(readJournal_ok hs _ _ _ _ _).2.2.1]
  apply journal_inputs _ ((BlockState.primary hs).leaf_weight p)
  apply level (uniform v)
  intro i hi
  rw [image_at hi]
  exact ok.mass _ hi

theorem schedule {s : Blocks.Work} (state : Blocks.State v db ids s m) (big : 256≤j)
    (ok : Postponed v past) (fresh : Fresh v past p) :
    let f := v.data.frame.epoch.head
    let q := plan (degree j) f.ranks
    let x := journal v past p
    Group.Stages hs m db (image v past) (degreeLog j) ids ((BlockState.primary hs).singleton p).ret
      x.result.steps x.result.final (ids.drop q.levels) q.retired := by
  let f := v.data.frame.epoch.head
  let g := degree j
  have normal : DCH.Blocks.normalized g (f.ranks.map List.length) := by
    have bound : 2≤g := Nat.pow_le_pow_right (by decide : 0<2) (epoch_scales big).1
    have counts : f.ranks.map List.length=DCH.Blocks.schedule g v.data.frame.epoch.count :=
      v.data.frame.epoch.valid.2.1.1
    rw [counts];exact (DCH.Blocks.schedule_spec bound _).1
  have steps := (Group.stages hs (image v past) _ (degreeLog j) 0 state.ready.rank.header
    state.ready.rank.rows normal (separate ok fresh)).1
  rw [(readJournal_ok hs _ _ _ _ _).1] at steps
  exact steps

end Historical
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
