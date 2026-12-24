module

public import DCH.Parametric.BucketWalk
import Mathlib.Tactic

/-! Exact external frames and population bounds for a sequence of
geometric bucket operations. Unregistered resident pages keep their slots. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native
open PointerMachine HeapFrame Parametric Incidence
open ResidentFleet (Slot)
open Registry.Native (Directory)
open scoped Classical

theorem Joint.live {c e D page point h l m} (old : Joint c e D page point h l m) : area c D m⊆h.keys := by
  apply Finset.union_subset _ (storage_live old.registry)
  intro i hi;obtain ⟨j,hj,in_⟩ := Finset.mem_biUnion.mp hi
  exact ResidentFleet.slot_live (old.fleet.slots _ hj) in_

theorem Joint.mono {c e D page point h l m k} (old : Joint c e D page point h l m)
    (same : ∀i∈area c D m,k.lookup i=h.lookup i) : Joint c e D page point k l m := by
  have reg_ (f r) (hr : r∈c.nodes.live) := same _ (Finset.mem_union_right _ (loc_mem c hr f))
  exact ⟨old.registry.mono reg_,old.closed,old.labels.mono (reg_ none),⟨fun j hj => ResidentFleet.slot_mono (old.fleet.slots _ hj)
    (fun i hi => same i (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,hj,hi⟩))),old.fleet.apart⟩,old.apart,old.allocated⟩

def overhead (h : Rows 6) (c : Directory) (D : Finset ℕ) (m : ℕ→Slot) := (h.keys\area c D m).card+(storage c).card
def capacity (D : Finset ℕ) (m : ℕ→Slot) := ResidentCommands.capacity D (ResidentCommands.summary m)

theorem Joint.space {c e D page point h l m} (old : Joint c e D page point h l m) : h.keys.card≤overhead h c D m+capacity D m := by
  have eq : h.keys\ResidentFleet.region D m=(h.keys\area c D m)∪storage c := by
    ext i
    have live := storage_live old.registry (x:=i)
    have away : i∈storage c → i∉ResidentFleet.region D m := fun hi => Finset.disjoint_left.mp old.apart hi
    simp only [area,Finset.mem_sdiff,Finset.mem_union];tauto
  have bound := ResidentCommands.fleet_space old.fleet
  rw [eq] at bound
  exact bound.trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)

theorem Transition.trans {c e D page point h k a m b v} {db d' : State H}
    (x : Transition c e D page point h k m b db) (y : Transition c e D page point k a b v d') :
    Transition c e D page point h a m v d' := by
  refine ⟨y.joint,y.aligned,x.frame.trans y.frame,fun i => (y.headers i).trans (x.headers i),
    fun i hi => (y.pages i hi).trans (x.pages i hi),?_,fun i hi => (y.dormant i hi).trans (x.dormant i hi),
    fun r hr => (y.descriptors r hr).trans (x.descriptors r hr)⟩
  intro i hi;have eq := y.extents i hi;rw [x.headers] at eq;exact eq.trans (x.extents i hi)

theorem Transition.id {c e D page point h m} {db : State H} (old : Joint c e D page point h db.links m) (align : Aligned c page m db) :
    Transition c e D page point h h m m db :=
  ⟨old,align,⟨rfl,fun _ _ _ => rfl⟩,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Transition.overhead_eq {c e D page point h k m b} {db : State H} (out : Transition c e D page point h k m b db) :
    overhead k c D b=overhead h c D m := by simp only [overhead,out.frame.keys]

theorem place_capacity {hp : VerticalHeap H cost} {c e D page point h k m b db i dest}
    (align : Aligned c page m db) (valid : Valid hp point db) (fresh : db.links.actual.owner i=none)
    (room : Registry.Native.Room c dest)
    (out : Transition c e D page point h k m b (BucketMemory.place hp point db i dest).ret) :
    capacity D b≤capacity D m+7 := by
  have change := (BucketMemory.place_ok hp point db valid i fresh dest).2.2.2.1
  have at_ (j) (hj : Ref.head j∈c.nodes.live) := congrArg Prod.fst (out.aligned.slots _ hj)
  have before (j) (hj : Ref.head j∈c.nodes.live) := congrArg Prod.fst (align.slots _ hj)
  have field (j) (hj : Ref.head j∈c.nodes.live) :
      (b (page j)).image.points=(if dest=some j then {point i} else ∅)∪(m (page j)).image.points := by
    simpa only [ResidentCommands.summary] using (at_ j hj).trans ((change j).trans (congrArg _ (before j hj).symm))
  let sz := fun (v : Slot) => 2+7*v.image.points.card
  change ∑r∈D,sz (b r)≤(∑r∈D,sz (m r))+7
  have stable (r) (other : ∀u,dest=some u → page u≠r) : sz (b r)=sz (m r) := by
    by_cases active : ∃j,Ref.head j∈c.nodes.live ∧ r=page j
    · obtain ⟨j,hj,rfl⟩ := active
      have ne : dest≠some j := fun eq => other j eq rfl
      simp [sz,field j hj,ne]
    · have idle (j) (hj : Ref.head j∈c.nodes.live) : r≠page j := fun eq => active ⟨j,hj,eq⟩
      rw [out.dormant r idle]
  cases dest with
  | none => have eq := Finset.sum_congr (s₁:=D) rfl (fun r _ => stable r (by simp));omega
  | some u =>
    have head := room u rfl
    have mem := out.joint.allocated _ head
    have pointBound : (b (page u)).image.points.card≤(m (page u)).image.points.card+1 := by
      rw [field u head];simpa using Finset.card_insert_le (point i) (m (page u)).image.points
    have same := Finset.sum_congr (s₁:=D.erase (page u)) rfl (fun r hr => stable r (by
      intro j eq;cases Option.some.inj eq;exact Ne.symm (Finset.mem_erase.mp hr).1))
    have xs := Finset.sum_erase_add D (fun r => sz (b r)) mem
    have ys := Finset.sum_erase_add D (fun r => sz (m r)) mem
    simp only [sz] at *;omega

end DCH.IntervalTree.BucketMemory.Native
