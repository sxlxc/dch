module
public import DCH.Unified.Merger.DisjointCoreCreate.Projection
public import DCH.Unified.Merger.MergerInit.Direction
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

open MergerBands Seeding Filter SymbolicCreate
open MergerInit (initialBands initialBands_spec source_pool)

def gaps (I : Inputs) (b : Bool) := (initialBands I b).flatMap Gaps.Band.gaps

/-- A band on one lane clips the opposite lane. -/
def cutPlan (I : Inputs) (b : Bool) :=
  symGapScan (gaps I (!b)) (MergerInit.source I b)

def SeedPlan (I : Inputs) (t : Params) (A B : List Point) (side : Bool) :=
  ∃ (ha : A = UpperChain A.toFinset) (d : Directional A B ha),
    d.Runs ∧ d.Correct ∧ Tiled d ∧
    List.Forall₂ (fun (c : SymShortcut) (k : Shortcut) =>
      k.left = c.left.eval t ∧ k.right = c.right.eval t) (cutPlan I (!side)) d.out.cuts ∧
    ((cutPlan I (!side)).filterMap (·.evalOption t)).toFinset = d.out.cuts.toFinset

variable {I : Inputs}

theorem plan_realized (legal : I.Legal) :
    (∀ᶠ t in levels, Init.Realization I (initialBands I false) (initialBands I true) t) ∧
    (Init.batch (east I) (initialBands I false)).size +
      (Init.batch (west I) (initialBands I true)).size ≤ 80*TieBookWrapper.volume I := by
  obtain ⟨one,left⟩ := initialBands_spec legal false
  obtain ⟨two,right⟩ := initialBands_spec legal true
  exact Init.realize_pair legal (left.and right)
    ((Init.certifies (source_pool I true) one).and (Init.certifies (source_pool I false) two))

theorem plan_size (legal : I.Legal) :
    (gaps I false).length + (gaps I true).length + I.left.length + I.right.length + 8 ≤
      80*TieBookWrapper.volume I := by
  have le := (plan_realized legal).2
  simp [Init.batch,Renew.initial,Renew.Window.size,west,east,wrap] at le
  simp [gaps];omega

private theorem plan_of_produced {t : Params} {A B : List Point} {side : Bool}
    {ha : A = UpperChain A.toFinset}
    (gp : GeneralPosition (A.toFinset ∪ B.toFinset : Finset Point))
    (dis : Disjoint A.toFinset B.toFinset) (inner : InteriorCrossings A.toFinset B.toFinset)
    (prod : Init.Produced t A B (MergerInit.source I (!side)) (initialBands I side) ha) :
    SeedPlan I t A B side := by
  obtain ⟨d,run,ok,order,fam,_⟩ := prod
  refine ⟨_,d,run,ok,fun z _ => piece_tiling gp dis inner (Directional.Correct.cuts d ok) z,?_,?_⟩
  · unfold cutPlan gaps;rw [Bool.not_not];exact order
  change symCreateFamily t ([],symGapScan (gaps I side) (MergerInit.source I (!side))) = _ at fam
  simpa [symCreateFamily,cutPlan] using fam

theorem plan (legal : I.Legal) :
    ∀ᶠ t in levels, let J := painted t I ∅
      ∀ b, SeedPlan I t (J.side b) (J.side (!b)) b := by
  filter_upwards [(plan_realized legal).1,TieBookWrapper.initial I,
    TieBookWrapper.padded legal ∅,seed_nested legal] with t geom eq pad nested
  obtain ⟨ok,l,r⟩ := geom
  obtain ⟨_,_,n⟩ := nested
  change painted t I ∅ = evaluated t I at eq
  change TieBookWrapper.Padded I (painted t I ∅) at pad
  rw [eq] at pad n ⊢
  intro J b
  cases b
  · exact plan_of_produced pad.general pad.apart (fun _ a b => (n.common a b).2) l
  exact plan_of_produced (by rw [Finset.union_comm];exact pad.general) pad.apart.symm
    (fun _ a b => (n.common b a).1) r

end DCH.Unified.Merger.DisjointCoreCreate
