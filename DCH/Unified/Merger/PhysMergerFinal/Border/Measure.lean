module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Run
public import DCH.Unified.Merger.TwoPhaseEngine.OutwardFuel
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}


open Start
open MergerCharges CertRefine
variable {x : Data} {sd : Bool} {h base : Heap} {loc : Point → Loc}
  {v t : State} {m B limit k : ℕ} {a b : Contact.Bank} {z : Forward.Aux} {r : Forward.Scratch}

open DCH.Merger.Physical BridgeCode

def perPivot := 19 + (20 + (Wing.rate*2 + 1 + (6+aboveCode.cost))) + (Wing.C_clip_base+10)

def visible (e : PhaseEvent S T H) :=
  openColumns (UpperChain (discretize T H)) e.low e.high

theorem selected_cost {entries : List (PhaseEvent S T H × Point)}
    (near : ∀ x ∈ entries, Forward.Nearest x)
    (re : ∀ x ∈ entries, x.1.Realized W)
    (no : ((entries.map Prod.fst).map Refine.columns).sum = 0) :
    (entries.map measured).sum ≤ perPivot * entries.length +
      Wing.C_clip_step * ((entries.map Prod.fst).map visible).sum := by
  induction entries with
  | nil => simp
  | cons point rest ih =>
    obtain ⟨event,anchor⟩ := point
    have loc := (near (event,anchor) List.mem_cons_self).2.2
    have tail := ih (fun _ h => near _ (.tail _ h)) (fun _ h => re _ (.tail _ h))
    cases event with
    | selected l h v c =>
      simp only [List.map_cons,List.sum_cons,Refine.columns,zero_add] at no
      specialize tail no
      have eq : c.origin = v.p := (re _ List.mem_cons_self).1
      change openColumns _ anchor.1 v.p.1 = 0 at loc
      rw [←eq] at loc
      simp only [perPivot,Nat.mul_succ] at tail
      simp only [List.map_cons,List.sum_cons,List.length_cons,measured,perPivot,classifyFee,loc,
        normalCost,visible,PhaseEvent.low,PhaseEvent.high,Nat.mul_succ,Nat.mul_add]
      omega
    | inverted =>
      have contradiction := congrArg Multiset.card no
      simp [Refine.columns] at contradiction

theorem columns_bound (run : CellTrace W j.a j.d j.state bs es)
    (model : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1) :
    (es.map visible).sum ≤ allowance (UpperChain (discretize T H)) j := by
  have events := (run.events model).1
  have sum := PhaseEvent.sum_swept es (UpperChain (discretize T H)) false events.ordered
  simp only [Bool.false_eq_true,↓reduceIte] at sum
  unfold visible
  rw [sum]
  apply List.countP_mono_left
  simp only [decide_eq_true_eq]
  rintro p _ ⟨e,m,_,lt,gt⟩
  exact ⟨(events.fits e m).1.trans_lt lt,gt.trans_le (events.fits e m).2⟩

theorem measured_le (run : CellTrace W j.a j.d j.state bs es)
    (model : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1)
    (above : Above (discretize T H) j)
    {entries : List (PhaseEvent S T H × Point)}
    (same : (entries.map Prod.fst : Multiset (PhaseEvent S T H)) = (es : Multiset _))
    (near : ∀ x ∈ entries, Forward.Nearest x) :
    (entries.map measured).sum ≤ perPivot * es.length +
      Wing.C_clip_step * allowance (UpperChain (discretize T H)) j := by
  have perm := Multiset.coe_eq_coe.mp same
  have n := perm.length_eq
  rw [List.length_map] at n
  have cap := selected_cost (W:=W) near (fun a m => (run.events model).1.realized _
    (perm.subset (List.mem_map_of_mem m))) (((perm.map Refine.columns).sum_eq).trans (ordinary run above).2)
  rw [n,(perm.map visible).sum_eq] at cap
  exact cap.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (columns_bound run model)) _)

end DCH.Unified.Merger.PhysMergerFinal.Border
