module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Measure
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

variable {ys : List SiteData} {cost : ℕ}

def bufferRate := Mixed.price + perPivot + 2*Mixed.price + Forward.extraRate + C_slice + 200

theorem arithmetic {rate next before work fixed billed queries entry reserve units A F V C U B : ℕ}
    (pay : work + rate*next ≤ rate*before + fixed*queries)
    (count : queries ≤ 1+2*entry)
    (extra : billed ≤ work + C*units + 1)
    (cap : C*units < reserve+C)
    (lim : reserve ≤ A*entry + V*U) :
    billed + (6 + F*(1+B+entry) + 1 + (52*(2*entry+1)+5)) + rate*next ≤
      rate*before + (fixed+A+2*fixed+F+C+200)*(1+B+entry) + V*U := by
  have bound := Nat.mul_le_mul_left fixed count
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm fixed 2,Nat.mul_assoc 2 fixed] at bound ⊢
  omega

theorem Bill.charged (bill : Bill τ j W B cost ys)
    (model : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1)
    (above : Above (discretize T H) j) (frame : j.a.Ordered j.d) :
    ∃ rows es, List.Perm rows ys ∧ Refine.Forest W τ [j] rows es ∧
      TreeBill (archiveReserve [j.z]) (archiveReserve ys) cost
        (bufferRate * (1+B+es.length) +
          Wing.C_clip_step * allowance (UpperChain (discretize T H)) j) := by
  obtain ⟨bs,es,rows,work,entries,trace,perm,matched,seg,same,_,near,rfl⟩ := bill.trace
  obtain ⟨ops,tree,fees,count,spent⟩ := seg.paid
  have pay := tree.bounded (b:=Mixed.price) (fun i m => (fees i m).le)
  have acc : archiveReserve rows = archiveReserve ys := (perm.map _).sum_eq
  rw [acc] at pay
  have lim := measured_le trace model above same near
  refine ⟨rows,es,perm,?_,?_⟩
  · have ord := (frame : j.a.Ordered j.d)
    exact .cons ⟨ord,model,above⟩ trace matched .nil
  unfold TreeBill
  rw [←Nat.add_assoc _ (bufferRate * _) _]
  exact arithmetic pay count spent (sliceUnits_bound _).2 lim

end DCH.Unified.Merger.PhysMergerFinal.Border
