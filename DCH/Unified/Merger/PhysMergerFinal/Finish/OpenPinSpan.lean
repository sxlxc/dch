module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinReverseCover
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinRoute
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinChanges
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Range.Lead
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)

open Overlay Historical PhysMergerStep
open CertRefine.Seed (Contains)
open DisjointCoreBack.Hull
open Start.Probe (TableWidth TableMem)
open TwoPhaseEngine.FrontWire (Source Load)
namespace OpenPin
open PinUndo
variable {d : Bool} {z : SiteData} {τ : Params}

open TieBookWrapper (Row)
variable {m : Reader} {vs' : View} {v : Loc} {g before : Heap}
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open PinCourse Set SpineCore.Init
variable {x : Data} {w : Loc} {t : Params} {A : Inputs} {c : Columns}


def inside (x : Data) (t : Params) (lo hi : ℝ) (v : Loc) : Bool :=
  decide (Enabled x v ∧ (v.eval t).1 ∈ Ico lo hi)

theorem add_inside (x : Data) (t : Params) (lo p hi : ℝ) (vs : List Loc) :
    (vs.filter (inside x t lo hi)).length ≤
      (vs.filter (inside x t lo p)).length + (vs.filter (inside x t p hi)).length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have cover : inside x t lo hi v → inside x t lo p v ∨ inside x t p hi v := by
      simp only [inside,decide_eq_true_eq,mem_Ico]
      rintro ⟨en,l,r⟩
      exact (lt_or_ge (v.eval t).1 p).imp (fun lt => ⟨en,l,lt⟩) (fun ge => ⟨en,ge,r⟩)
    simp only [List.filter_cons]
    split_ifs <;> try simp only [List.length_cons]
    all_goals first | omega | tauto

structure Span (x : Data) (d : Bool) (t : Params) (lo hi : ℝ) : Prop where
  ord : (x.lane (!d)).Pairwise (fun a b => (a.eval t).1 < (b.eval t).1)
  small : ((x.lane (!d)).filter (inside x t lo hi)).length ≤ 66

variable {pre tail : List SiteData} {z' : SiteData}

theorem span (cert : Certificate t A x) (gr : Graph x root g) (model : Cross.Model t A I x c)
    (paired : History.Paired t A x (!d))
    (adj : spine x = pre ++ z::z'::tail)
    (m : z.polarity = d) (m' : z'.polarity = d) :
    Span x d t (c.lo z) (c.hi z') := by
  refine ⟨Selective.increasing model _,(add_inside x t _ (c.hi z) _ _).trans ?_⟩
  have a := Selective.small cert gr model paired (z:=z) (by simp [adj]) (by rw [m];cases d <;> decide)
  have b := Selective.small cert gr model paired (z:=z') (by simp [adj]) (by rw [m'];cases d <;> decide)
  have e := model.shape.order.adjacent _ _ _ _ adj
  change ((x.lane (!d)).filter (inside x t (c.lo z') (c.hi z'))).length ≤ 33 at b
  rw [← e] at b
  exact Nat.add_le_add a b

theorem subset (model : Cross.Model t A I x c)
    (adj : spine x = pre ++ z::z'::tail)
    {s : SiteData} (ms : s ∈ [z,z'])
    (pos : (v.eval t).1 ∈ Ico (c.lo s) (c.hi s)) :
    (v.eval t).1 ∈ Ico (c.lo z) (c.hi z') := by
  have a := model.shape.order.width z (by simp [adj])
  have b := model.shape.order.width z' (by simp [adj])
  have e := model.shape.order.adjacent _ _ _ _ adj
  simp at ms
  simp only [mem_Ico] at *
  rcases ms with rfl|rfl <;> constructor <;> linarith

end OpenPin
end DCH.Unified.Merger.PhysMergerFinal.Finish
