module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Install
public import DCH.Unified.Merger.PhysMergerFinal.Cost.General
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Cover
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Cost
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront
open TieBookWrapper (Heap Row Mem Split)
open MergerBands GuardWindow GuardWindowBridge Schedule Queue
open FingerTree24Mut (Step)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open DisjointCoreWindow SpineCore SpineFront PerturbCmp Filter
open TieBookWrapper (Name)
open TaggedLane PointerBridgeSearch TaggedBridgeSearch
open Start.Bridge (side hull_of_side union_sides)
open Set

variable {x y : Data} {h g base : Heap} {root : ℕ} {I J A B : Inputs} {K G : Finset Point}
  {u : Name} {w : Words} {a : Anchors} {lo hi v : Loc} {b flip d dir : Bool}
  {pkt : List Point} {vs : List Loc} {p : Point} {o : OwnerRec} {τ : Params} {j : Fin 6}

open DCH.Merger.Physical.BridgeCode BypassTable Overlay CutList
variable {e : Point × Point} {view : SpliceView}


def bank (x : Data) (lo v hi : Loc) (τ : Params) (d : Bool) : List DCH.Merger.Physical.BridgeCode.Saved :=
  ((damageOwners x lo v hi).toList.filter (fun o => decide (Active lo v hi o (o.right.side == d)))).map
    (fun o => ⟨o.addr,asCell τ (o.src (o.right.side == d)),asCell τ (redirect lo v hi o (o.right.side == d))⟩)

theorem selected (cert : Certificate τ A x) (m : o ∈ DisjointCoreFront.owners x) :
    (o.dst dir).side = d ↔ dir = (o.right.side == d) := by
  obtain ⟨z,a,j⟩ := List.mem_filterMap.mp m
  have opposite := (cert.sources z a o j).1
  cases dir
  · change o.left.side = d ↔ _
    rw [opposite]
    cases o.left.side <;> cases d <;> decide
  change o.right.side = d ↔ _
  cases o.right.side <;> cases d <;> decide

theorem bank_mem (cert : Certificate τ A x) :
    e ∈ savedPairs (bank x lo a.pivot hi τ d) ↔ ∃ o ∈ damageOwners x lo a.pivot hi, ∃ dir,
      (o.dst dir).side = d ∧ Active lo a.pivot hi o dir ∧
      e = ((o.src dir).eval τ,(redirect lo a.pivot hi o dir).eval τ) := by
  unfold savedPairs bank
  rw [List.mem_toFinset,List.map_map,List.mem_map]
  constructor
  · rintro ⟨o,m,rfl⟩
    obtain ⟨h,yes⟩ := List.mem_filter.mp m
    rw [Finset.mem_toList] at h
    exact ⟨o,h,o.right.side == d,(selected cert (owners_mem h)).mpr rfl,of_decide_eq_true yes,rfl⟩
  rintro ⟨o,h,dir,sd,act,eq⟩
  have dirEq := (selected cert (owners_mem h)).mp sd
  subst dir
  exact ⟨o,List.mem_filter.mpr ⟨Finset.mem_toList.mpr h,decide_eq_true act⟩,eq.symm⟩

def corners (x : Data) (lo v hi : Loc) (τ : Params) :=
  ({lo.eval τ,hi.eval τ} : Finset Point) ∪ bankEnds (bank x lo v hi τ)

theorem corner_count (graph : Graph x root base) (logical : Logical x I K u) :
    (corners x lo v hi τ).card ≤ 26 := by
  let M := bank x lo v hi τ
  let L := savedPairs (M true) ∪ savedPairs (M false)
  have few (d : Bool) : (savedPairs (M d)).card ≤ 6 := by
    unfold savedPairs
    refine (List.toFinset_card_le _).trans ?_
    simp only [M,bank,List.length_map]
    exact List.length_filter_le .. |>.trans (by rw [Finset.length_toList]; exact damageOwners_card graph logical ..)
  have cap : (L.biUnion (fun k => {k.1,k.2})).card ≤ L.card * 2 := calc
    _ ≤ ∑ k ∈ L, ({k.1,k.2} : Finset Point).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ L, 2 := Finset.sum_le_sum (fun k _ => Finset.card_le_two)
    _ = _ := by simp
  have lim : L.card ≤ 6 + 6 := (Finset.card_union_le ..).trans (Nat.add_le_add (few true) (few false))
  have cnt : (bankEnds M).card ≤ 24 := by change (bankEnds M).card ≤ L.card * 2 at cap; omega
  exact (Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_le_two cnt)


end DCH.Unified.Merger.PhysMergerFinal.Cost
