module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CandidateCharge
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete Cleanup
open scoped Classical

open Historical Overlay ArchiveWindow PerturbCmp Filter

def candidateSpace {S T H} (bs : List (SiteBand S T H)) (n : ℕ) :=
  2 * reverseSize T bs + 3 * n

def candidateCost {S T H} (bs : List (SiteBand S T H)) (n : ℕ) :=
  (treeRate + 17) * (n + reverseSize T bs) + 58 * n

/-- Keep the cost of constructing the reverse forests separate. The packing
scan itself, including every release, is paid out of the historical budget. -/
theorem coalescing_budget {s d J G old xs I K side pivot L flip extra}
    (input : TwoPhaseInput s d J G old xs I K side pivot L flip extra) :
    ∃ x root caller, x.lane = d.lane ∧ WindowPartition s d x root caller xs ∧
    ∀ᶠ τ in levels, ∃ (w : GeometricWindow τ I J K G side pivot L flip x xs)
        (p : w.model.Plan 125), w.opening = s.heap ∧
      ∀ {u f rel zs}, Phase.Registers s u →
      CoalescingStack (fun j b => j.Valid f x side τ b) f rel u.heap (saved u (arg 3))
        p.raw.reverse zs p.core.blocks.reverse →
      let bs := interiorBands p.raw
      let n := p.core.blocks.length
      ∃ t ys k, (packAndFuse side).Runs u t k (u.size + candidateSpace bs n) ∧
        Hardware.Audited (packAndFuse side) u t k (u.size + candidateSpace bs n) ∧
        SecondEntry d side (candidates side t) ys.reverse ∧
        (∀ i, i ∈ t.heap ↔ i ∈ f ∨ i ∈ zs.map SiteData.addr ∨ i ∈ owned ys) ∧
        (∀ z ∈ zs.reverse, Clean t.heap z) ∧
        (bs.filter isForward).Forall₂ rel zs.reverse ∧
        p.core.blocks.Forall₂ (CandidateModels side τ) ys ∧
        zs.length + ys.length = bs.length ∧
        p.traversal + p.publication + k + archiveReserve ys + 388*p.bank +
          archiveReserve (d.exteriorSites false) + archiveReserve (d.exteriorSites true) +
          archiveReserve xs ≤ old + 388*w.model.oldPotential 125 + C_tp*(1+L.length) +
            candidateCost bs n := by
  obtain ⟨x,root,caller,lane,layout,geo⟩ := input.planned_budget
  refine ⟨x,root,caller,lane,layout,?_⟩
  filter_upwards [geo] with τ win
  obtain ⟨w,p,eq,budget⟩ := win
  refine ⟨w,p,eq,?_⟩
  intro u f rel zs seen stack bs n
  obtain ⟨t,g,ys,k,go,audit,entry,_,_,domain,clean,fw,bw,count,pay⟩ :=
    plan_candidates input seen p stack
  obtain ⟨space,cost⟩ := candidate_charge p.core bw
  rw [space] at go audit
  rw [cost] at pay
  refine ⟨t,ys,k,go,audit,entry,domain,clean,fw,bw,count,?_⟩
  unfold candidateCost
  dsimp only [bs,n]
  omega

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
