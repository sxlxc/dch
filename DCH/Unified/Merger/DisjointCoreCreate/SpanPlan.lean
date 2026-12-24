module
public import DCH.Unified.Merger.DisjointCoreCreate.Spans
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

open Overlay SymbolicCreate MergerInit Filter Seeding
namespace Archive

variable {I : Inputs} {x : Data} {t : Params}

theorem cells_spec (legal : I.Legal) (b : Bool) :
    ∀ᶠ p in levels, let J := painted p I ∅
      ∃ V, (initializeSelected (J.side b) (J.side (!b))).1 = some V ∧
        (cells I b).map (project p) =
          (realBands (J.side b) (J.side (!b))).flatMap (spans (originColumns V)) := by
  filter_upwards [events_correct legal b,Ray.stream_correct legal b,accurate I.points,
    TieBookWrapper.initial I,TieBookWrapper.padded legal ∅] with p gate cand cmp eq pad
  change painted p I ∅ = evaluated p I at eq
  change TieBookWrapper.Padded I (painted p I ∅) at pad
  rw [eq] at pad ⊢
  let J := evaluated p I
  have good : (Inputs.mk (J.side b) (J.side (!b))).Legal := by
    cases b
    · exact pad.legal
    exact ⟨pad.legal.2,pad.legal.1⟩
  have gp : GeneralPosition ((J.side b).toFinset ∪ (J.side (!b)).toFinset : Finset Point) := by
    cases b
    · exact pad.general
    rw [Finset.union_comm];exact pad.general
  have sep : Disjoint (J.side b).toFinset (J.side (!b)).toFinset := by
    cases b
    · exact pad.apart
    exact pad.apart.symm
  have order : (realBands (J.side b) (J.side (!b))).Pairwise (fun a c => a.2 ≤ c.1) := by
    rw [show J.side b = UpperChain (J.side b).toFinset from good.1,
      show J.side (!b) = UpperChain (J.side (!b)).toFinset from good.2]
    exact realBands_order gp sep
  obtain ⟨V,init,rows,sorted,_⟩ := greedy_initial good cmp cand
  have align_ : MergerInit.Aligned I b p := ⟨gate,GateSpec.windows gate⟩
  exact ⟨V,init,slice_eval V cmp rows sorted (safe_windows align_) align_.2 order (fun _ _ => rfl)⟩

def Written (p : Params) (J : Inputs) (I : Inputs) (b : Bool) (x : Data) :=
  List.Forall₂ (Matches p (J.side b).toFinset (J.side (!b)).toFinset (x.family p (!b)))
    ((cells I b).map (project p)) ((x.archive b).filter fun s => s.owner.isNone)

theorem seed_archive (legal : I.Legal) (b : Bool)
    (sym : (x.cuts (!b)).map Cut.symbolic = cutPlan I (!b)) :
    ∀ᶠ p in levels, let J := painted p I ∅
      Written p J I b x → Certified p (J.side b) (J.side (!b)) (x.family p (!b))
        ((x.archive b).filter fun s => s.owner.isNone) := by
  filter_upwards [cells_spec legal b,plan legal] with p rows spec
  intro J written
  obtain ⟨V,init,eq⟩ := rows
  obtain ⟨_,d,run,ok,tile,_,family⟩ := spec b
  rw [← sym,List.filterMap_map] at family
  have fam : x.family p (!b) = d.out.cuts.toFinset := family
  have result := run.start
  simp only [initialReal,init,Option.some.injEq] at result
  have sel : d.out.selections = V := congrArg Batch.selections result.symm
  rw [fam]
  apply certified d run ok tile
  rw [sel,← eq]
  rw [← fam];exact written

end Archive
end DCH.Unified.Merger.DisjointCoreCreate
