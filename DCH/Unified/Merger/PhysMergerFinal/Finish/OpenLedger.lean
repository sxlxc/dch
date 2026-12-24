module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenTiles
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Available
public import DCH.Unified.Merger.PhysMergerFinal.Border.Execute
import Mathlib.Tactic

/-! Charge each opening to lost origins, except for a bounded number of old markers. -/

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


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
set_option maxRecDepth 16384
namespace EnclosedSpan
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}

open DCH.Merger.Physical BridgeCode MergerCharges GuardIndex
open Refine (RecordsSelections)
variable {tab' : CandidateTable T} {x finalX : Data} {sd : Bool} {j₀ : Refine.Job T S R}
  {base : Heap} {o : Forward.Memory} {ys rows : List SiteData} {k n : ℕ}

theorem returned_of_solved (out : Solved x sd τ j₀ k o ys n tab' base) :
    Returned τ j₀.a j₀.d tab' ys := by
  obtain ⟨cells,al,_⟩ := out.1.archive
  exact ⟨cells,by simpa only [List.append_nil] using History.append_rows al .nil⟩

theorem records_of_marked (saved : Second.marked τ ys ⊆ marks τ finalX) :
    RecordsSelections τ ys (marks τ finalX) :=
  fun z m d md kd => saved (Selection.marked_iff.mpr ⟨z,m,d,md,kd,rfl⟩)

theorem unmask {L : List Point} {old new masked A : Finset Point}
    (used : consumedOrigins I J L (old \ masked) new b A) :
    consumedOrigins I J L old new b (A \ masked) := by
  intro v m
  obtain ⟨ma,no⟩ := Finset.mem_sdiff.mp m
  simpa only [departureCredit,phase,Finset.mem_sdiff,no,not_false_eq_true,and_true]
    using used v ma

theorem marked_size (τ : Params) (zs : List SiteData) :
    (Second.marked τ zs).card ≤ 2 * zs.length := by
  unfold Second.marked
  apply (List.toFinset_card_le _).trans
  apply (List.length_filterMap_le ..).trans
  simp [List.length_flatMap,Nat.mul_comm]

theorem charge_counted (out : Solved x sd τ j₀ k o ys n tab' base)
    (step : PaintedStep first) (src : T = ((painted τ J G).side sd).toFinset)
    (tgt : S = ((painted τ J G).side (!sd)).toFinset)
    (small : rows.length ≤ 28)
    (cover : ∀ v ∈ marks τ job.x, v.1 ∈ Set.Ioo j₀.a.point.1 j₀.d.point.1 →
      v ∈ Second.marked τ rows)
    (saved : Second.marked τ ys ⊆ marks τ finalX) :
    TreeBill (archiveReserve [j₀.z]) (archiveReserve ys) n
      (refineRate * (k + 57 * Traversal.available first finalX)) ∧
    ys.length ≤ 57 * Traversal.available first finalX := by
  obtain ⟨_,legal,repl,_⟩ := step
  obtain ⟨A,used,cost,size_⟩ := out.2.2.2 (old:=marks τ job.x \ Second.marked τ rows)
    legal repl.symm src tgt
    (fun v _ hv mem => (Finset.mem_sdiff.mp mem).2
      (cover v (Finset.mem_sdiff.mp mem).1 hv))
    (records_of_marked saved)
  have loss := Traversal.used_le (first:=first) (x:=finalX) (unmask used)
  have bound : A.card ≤ (A \ Second.marked τ rows).card + (Second.marked τ rows).card := by
    apply le_trans _ (Finset.card_union_le _ _)
    exact Finset.card_le_card (by intro v m;by_cases h : v ∈ Second.marked τ rows <;>
      simp [m,h])
  have om := marked_size τ rows
  have len : (inputPoints first).length = xs.length := by
    simp [inputPoints,DisjointCoreFront.packet]
  change ys.length ≤ 1 + (A.card + (inputPoints first).length) at size_
  refine ⟨?_,by omega⟩
  apply le_trans cost
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  change 1 + (k + (A.card + (inputPoints first).length)) ≤ _
  omega

theorem charge (out : Solved x sd τ j₀ k o ys n tab' base)
    (step : PaintedStep first) (src : T = ((painted τ J G).side sd).toFinset)
    (tgt : S = ((painted τ J G).side (!sd)).toFinset)
    (small : rows.length ≤ 28)
    (cover : ∀ v ∈ marks τ job.x, v.1 ∈ Set.Ioo j₀.a.point.1 j₀.d.point.1 →
      v ∈ Second.marked τ rows)
    (saved : Second.marked τ ys ⊆ marks τ finalX) :
    TreeBill (archiveReserve [j₀.z]) (archiveReserve ys) n
      (refineRate * (k + 57 * Traversal.available first finalX)) := by
  exact (charge_counted out step src tgt small cover saved).1

end EnclosedSpan


end DCH.Unified.Merger.PhysMergerFinal.Finish
