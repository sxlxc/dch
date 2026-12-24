module
public import DCH.Unified.Merger.DisjointCoreCreate.CutPlan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open SymbolicCreate Filter Seeding
variable {t : Params} {I J : Inputs} {x : Data} {b : Bool}

structure CutFacts (x : Data) (J : Inputs) (t : Params) (b : Bool) : Prop where
  length : (x.cuts b).length ≤ (J.side b).length
  valid : ∀ c ∈ x.cuts b, (c.left.eval t).1 < (c.right.eval t).1
  active : ∀ k ∈ x.family t b, k.effective (J.side b).toFinset ∧
    k.Local (upperClosure (J.side (!b)).toFinset) (upperClosure (J.side b).toFinset)
  apart : (↑(x.family t b) : Set Shortcut).PairwiseDisjoint
    (fun k => k.extent (upperClosure (J.side b).toFinset))

private theorem related {cs : List SymShortcut} {ks : List Shortcut}
    (rel : cs.Forall₂ (fun c k => k.left = c.left.eval t ∧ k.right = c.right.eval t) ks) :
    ∀ c ∈ cs, (c.left.eval t).1 < (c.right.eval t).1 := by
  induction rel with
  | nil => simp
  | @cons c k _ _ pair _ ih =>
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · have lt := k.ordered
      rw [pair.1,pair.2] at lt;exact lt
    exact ih _ m

theorem cut_facts (plan_ : SeedPlan I t (J.side (!b)) (J.side b) (!b))
    (eq : (x.cuts b).map Cut.symbolic = cutPlan I b) : CutFacts x J t b := by
  obtain ⟨_,d,_,ok,_,rel,fam⟩ := plan_
  rw [Bool.not_not,← eq] at rel fam
  have family : x.family t b = d.out.cuts.toFinset := by
    rw [List.filterMap_map] at fam
    exact fam
  refine ⟨?_,?_,?_,?_⟩
  · have count := rel.length_eq
    rw [List.length_map] at count
    exact count.le.trans ok.count
  · intro c m
    exact related rel _ (List.mem_map_of_mem m)
  · rw [family]
    exact fun k m => ok.active _ (List.mem_toFinset.mp m)
  rw [family];exact ok.disjoint

theorem initialCutFacts (legal : I.Legal) (eq : ∀ b, (x.cuts b).map Cut.symbolic = cutPlan I b) :
    ∀ᶠ t in levels, ∀ b, CutFacts x (painted t I ∅) t b := by
  filter_upwards [plan legal] with t p
  intro b
  have spec := p (!b)
  rw [Bool.not_not] at spec
  exact cut_facts spec (eq _)

theorem cut_count (legal : I.Legal)
    (src : ∀ b, (x.lane b).map Loc.point = source I ∅ b)
    (eq : ∀ b, (x.cuts b).map Cut.symbolic = cutPlan I b) (b : Bool) :
    (x.cuts b).length ≤ (x.lane b).length := by
  obtain ⟨_,facts,pad⟩ := ((initialCutFacts legal eq).and (TieBookWrapper.padded legal ∅)).exists
  apply (facts b).length.trans
  have len := congrArg List.length (src b)
  cases b
  · simp [source,wrap] at len
    exact pad.left.le.trans len.ge
  simp [source,wrap] at len
  exact pad.right.le.trans len.ge

end DCH.Unified.Merger.DisjointCoreCreate
