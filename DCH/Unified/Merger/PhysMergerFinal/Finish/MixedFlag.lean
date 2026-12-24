module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MixedOrder
import Mathlib.Tactic

/-! Source vertices parameterize transverse equality events uniquely on the two chains. -/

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
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)



open DisjointCoreCreate Relabel
open ArchiveNames
namespace Assemble
variable {ctx : Context q} (c : Records q ctx) (ids : List ℕ) (g : Heap)
  (pre post : Bool → List SiteData) (rim : List Loc)
  {z : SiteData} {o : OwnerRec} {d : Bool} {k : Heap} {j : Job}


open SpineCore.Init SpineCore.Init.Cross
open Reverse (EventAt)
open Contact (firstNode lastNode)
open Ticket (Trace Stamped Mark)
open Set
variable {item : Event} {pt : Mark job τ} {ms : List (Mark job τ)}
  {east : Bool} {e : EventAt job τ}

open Overlay
open Codec.Source (Label)
variable {A B : Inputs} {u₁ v₁ a₁ : Point} {i n : ℕ}

variable {bs : List (SiteBand (Launch.oldInner job τ) (Launch.edited job τ) (Launch.family job τ))}
  {x₁ x₂ : ℝ} {m : Mark job τ} {it : Event} {ii : CrossingWire.Item}
open Launch (oldInner edited oldOuter family)

def Flag (A : Inputs) (v : Point) (x : ℝ) :=
  ∃ d, ∃ w : Joint A d, w.e.l = v ∧ w.e.point.1 = x

theorem Flag.single (one : Flag A u₁ x₁) (two : Flag A u₁ x₂)
    (apart : Disjoint A.left.toFinset A.right.toFinset) : x₁ = x₂ := by
  obtain ⟨_,_,rfl,rfl⟩ := one
  obtain ⟨_,_,eq,rfl⟩ := two
  exact same_left apart eq.symm

theorem opposite_impossible {S T : Finset Point} (a : Turn S T) (b : Turn T S)
    (eq : a.e.point.1 = b.e.point.1) : False := by
  have first := b.i.column
  have last := b.e.column
  rw [b.same,←eq] at first
  rw [←eq,←a.same] at last
  have l := at_column b.i.edge (e:=a.e) (Ioo_subset_Icc_self first)
  have r := at_column b.e.edge (e:=a.i) (Ioo_subset_Icc_self last)
  have bad := b.slope
  unfold Axis.Opens at bad
  rw [l.1,l.2,r.1,r.2] at bad
  exact lt_asymm a.slope bad

theorem Flag.unique (one : Flag A u₁ x₁) (two : Flag A v₁ x₁) : u₁ = v₁ := by
  obtain ⟨d,a,rfl,rfl⟩ := one
  obtain ⟨d',b,rfl,e⟩ := two
  by_cases same : d = d'
  · subst d';exact Turn.left_iff.mpr e.symm
  cases d <;> cases d' <;> first | contradiction | exact (opposite_impossible b a e).elim

theorem joint_eq {d : Bool} (w : Joint A d) : w.e.point ∈ A.equalities := by
  rw [Inputs.equalities_sides _ d]
  exact ⟨w.e.front,w.same ▸ w.i.front⟩

theorem stamped_column (mark : Stamped job τ div m it) :
    m.2.point.1 = it.query.z.evalX τ := (Ticket.stamped_label mark).2

theorem issue_column (rep : Second.Repaired bs) (issued : Issued job τ j (east,e))
    (mark : (east,e) ∈ bs.reverse.flatMap Ticket.ends ∨ Ticket.Outer job τ east e) :
    Flag (painted τ J G) (j.a.eval τ) e.point.1 := by
  obtain ⟨d,w,l,_,eq⟩ := issued.joint rep (by
    rcases mark with m|ext
    · obtain ⟨v,same⟩ := Ticket.swap (e:=e) rep (Ticket.column_range rep.tiling m)
      exact ⟨v,same,Ticket.order_of_end rep m same⟩
    exact ext.2)
  exact ⟨d,w,l.symm,congrArg Prod.fst eq⟩

end Assemble
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
