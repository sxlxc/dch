module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PhaseResources
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open GuardWindowBridge Schedule Dispatch Fusion PointerBridgeSearch PerturbCmp Filter
open scoped Classical

variable {s t : State} {d : WindowData} {J I : Inputs} {G K : Finset Point}
    {old extra : ℕ} {xs : List SiteData} {side flip : Bool} {pivot : Point}
    {L : List Point} {q : Phase.Queue} {b : SearchBracket d}

theorem SearchBracket.Registers.reach (reg : b.Registers s) (seen : Phase.Reach s xs t q) :
    b.Registers t :=
  ⟨(seen.fixed _ (by decide) (by decide)).trans reg.ul,
   (seen.fixed _ (by decide) (by decide)).trans reg.uh,
   (seen.fixed _ (by decide) (by decide)).trans reg.vl,
   (seen.fixed _ (by decide) (by decide)).trans reg.vh,
   (seen.fixed _ (by decide) (by decide)).trans reg.left,
   (seen.fixed _ (by decide) (by decide)).trans reg.right⟩

theorem SearchBracket.Registers.stage (reg : b.Registers s) (z : SiteData)
    (c : Crossing.Contact) (back : Bool) :
    b.Registers (Crossing.staged (Walk.aimed s z back) c back) := by
  have keep (i : Fin 10) (h : 4 ≤ i.val) :
      saved (Crossing.staged (Walk.aimed s z back) c back) (Emit.source i) = saved s (Emit.source i) := by
    have off (j : Fin 10) (hj : j.val ≤ 2) : slot (Emit.source i) ≠ slot (Emit.source j) :=
      slots_ne (show 10+i.val ≠ 10+j.val by omega)
    rw [← Walk.aimed_keep s z back (Emit.source i)
      (fun e => by have v : 10+i.val = 7 := congrArg Fin.val e;omega)]
    cases back <;> simp only [Crossing.staged,reg_saved,Store.put,Bool.false_eq_true,ite_false,
      ite_true,Function.update_of_ne (off 0 (by decide)),Function.update_of_ne (off 1 (by decide)),
      Function.update_of_ne (off 2 (by decide))]
  exact ⟨(keep _ (by decide)).trans reg.ul,(keep _ (by decide)).trans reg.uh,
    (keep _ (by decide)).trans reg.vl,(keep _ (by decide)).trans reg.vh,
    (keep _ (by decide)).trans reg.left,(keep _ (by decide)).trans reg.right⟩

theorem TwoPhaseInput.search_registers
    (input : TwoPhaseInput s d J G old xs I K side pivot L flip extra) :
    ∃ b : SearchBracket d, b.Registers s ∧
      ∀ {t q}, Phase.Reach s xs t q → ∀ z c back,
        b.Registers (Crossing.staged (Walk.aimed t z back) c back) := by
  obtain ⟨b,r,_⟩ := input.search
  exact ⟨b,r,fun seen => (r.reach seen).stage⟩

theorem TwoPhaseInput.opening_rows
    (input : TwoPhaseInput s d J G old xs I K side pivot L flip extra) :
    ∃ x : Data, x.lane = d.lane ∧ ∀ᶠ τ in levels,
      ∃ w : GeometricWindow τ I J K G side pivot L flip x xs,
      w.model.part.live.bands.Forall₂ (fun band z =>
        OpenBand τ ((painted τ J G).side (!side)).toFinset band z ∧
        OpeningStops s.heap (d.lane (!side)) ((painted τ J G).side (!side)).toFinset band z) xs := by
  obtain ⟨x,_,_,lane,_,geo⟩ := input.geometry
  refine ⟨x,lane,?_⟩
  filter_upwards [geo] with τ win
  obtain ⟨w,eq⟩ := win
  exact ⟨w,by rw [← lane,← eq];exact w.aligned⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
