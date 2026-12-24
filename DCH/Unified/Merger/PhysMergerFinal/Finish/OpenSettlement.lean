module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceAccount
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBudget
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenCharges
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
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

set_option maxRecDepth 16384
namespace Block
open DisjointCoreCreate Relabel
open ArchiveNames
open Assemble
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {c : Records q} {x : Data} {w : SpineBack.Window}
  {ids : List ℕ} {g t : Heap} {pre post : Bool → List SiteData} {rim : List Loc}

open Border.Sequence
variable {us vs : List SiteData} {a' : Body q c} {name : Name}

namespace Accounting
open Refine
theorem renew_open (q : Routed r y events div initial final s a elapsed work)
    (edit : PerturbedEdit I K b p xs J G flip) (clean : Boundaries job.x)
    (search : Bridge.Searches job events div)
    {f₁ : First a (middle r) elapsed τ}
    (d : Passage f₁ s y events div initial final work) :
    Second.marked τ d.fresh ⊆ Second.marked τ q.pass.fresh := by
  obtain ⟨one,two⟩ := SweepNames.initial_names d edit clean
  obtain ⟨three,four⟩ := SweepNames.initial_names q.pass edit clean
  have eq := q.same_feeds d edit search
  have sta := subset (τ:=τ) one three
    (fun _ m => heap d _ (List.mem_append_left _ m))
    (fun _ m => heap q.pass _ (List.mem_append_left _ m)) (congrFun eq.symm 0)
  have edit := subset (τ:=τ) two four
    (fun _ m => heap d _ (List.mem_append_right _ m))
    (fun _ m => heap q.pass _ (List.mem_append_right _ m)) (congrFun eq.symm 1)
  have perm {as bs : List SiteData} (h : as.Perm bs) : Second.marked τ as = Second.marked τ bs := by
    ext p
    simp only [Selection.marked_iff,h.mem_iff]
  rw [Passage.fresh,Passage.fresh,Selection.appended,Selection.appended,
    perm d.result.weave.1.perm,perm q.pass.result.weave.1.perm,
    Selection.appended,Selection.appended]
  exact Finset.union_subset_union (Finset.union_subset_union sta edit) (Finset.Subset.refl _)

end Accounting

open Retiring MergerCharges EnclosedSpan
open GuardWindow.Queue (departures)
open Traversal (available)
variable {plan : DisjointCoreBack.Plan} {m count : ℕ}
  {rows kept old : List SiteData} {g₀ : Heap}

structure OpenSettlement (q : Routed r y events div initial final s a elapsed work)
    (x : Data) (plan : DisjointCoreBack.Plan) (w : SpineBack.Window)
    (first : First a (middle r) elapsed τ) (kept old rows : List SiteData)
    (m γ count : ℕ) : Prop where
  before : (q.pass.fresh.map (Selection.costView τ)).Perm
    ((kept ++ old).map (Selection.costView τ))
  after_ : ((x.both.filter (fun z => z.owner.isNone)).map (Selection.costView τ)).Perm
    ((kept ++ rows).map (Selection.costView τ))
  carried : Second.marked τ old ⊆ Second.marked τ rows
  paid : OpenBudget first x (archiveReserve old) rows m γ count
  limit : count ≤ 228
  entries : plan.count ≤ (sta q).length + (revised q).length + q.selected.items.length +
    rows.length + 64
  renewal : DisjointCoreBack.renewalSize plan.left + DisjointCoreBack.renewalSize plan.right ≤ 14
  visits : Selective.visits w ≤ (feeds q.pass 2).length + rows.length + 64

variable {f₁ : First a (middle r) elapsed τ}

theorem OpenSettlement.transfer (account : OpenSettlement q x plan w f₁ kept old rows m γ count)
    (edit : PerturbedEdit I K b p xs J G flip) (clean : Boundaries job.x)
    (search : Bridge.Searches job events div)
    (opt : Economy q) (graph : Graph x root g₀)
    (cert : BareCertificate τ (painted τ J G) x)
    (d : Passage f₁ s y events div initial final work) :
    Second.marked τ d.fresh ⊆ marks τ x ∧
      TreeBill (archiveReserve d.fresh) x.reserve m (γ * available f₁ x) ∧
      rows.length ≤ 228 * available f₁ x := by
  obtain ⟨costWas,marksWas⟩ := Selection.observations account.before
  obtain ⟨costNow,marksNow⟩ := Selection.observations account.after_
  rw [Selection.appended] at marksWas marksNow
  rw [Selection.plain_reserve graph cert] at costNow
  refine ⟨(Accounting.renew_open q edit clean search d).trans ?_,?_⟩
  · unfold marks
    rw [marksWas,marksNow]
    exact Finset.union_subset_union (Finset.Subset.refl _) account.carried
  have mem : Second.marked τ rows ⊆ marks τ x := by
    unfold marks
    rw [marksNow]
    exact Finset.subset_union_right
  obtain ⟨bill,len⟩ := account.paid mem
  refine ⟨?_,len.trans (Nat.mul_le_mul_right _ account.limit)⟩
  have le := opt d
  rw [costWas] at le
  rw [costNow]
  have r := bill.frame (archiveReserve kept)
  have eq (l r) : archiveReserve (l ++ r) = archiveReserve r + archiveReserve l := by
    simp [archiveReserve,Nat.add_comm]
  rw [eq] at le ⊢
  exact le_trans r (Nat.add_le_add (Nat.mul_le_mul_left _ le) le_rfl)

theorem OpenSettlement.bounds (account : OpenSettlement q x plan w f₁ kept old rows m γ count)
    (edit : PerturbedEdit I K b p xs J G flip) (search : Bridge.Searches job events div)
    (run : Join plan)
    (d : Passage f₁ s y events div initial final work)
    (cost : (departures run.qs run.rs).length ≤ 364 * available f₁ x)
    (small : rows.length ≤ 228 * available f₁ x) :
    plan.units run.qs run.rs ≤ (100+99000) * available f₁ x ∧
    Selective.visits w ≤ (100+99000) * available f₁ x := by
  have old := q.headers d edit search
  have feed := (feed_bound d).2
  rw [← q.same_feeds d edit search] at feed
  have length := q.crossings
  have entries := account.entries
  have reserve := account.renewal
  have visits := account.visits
  have room : Traversal.allowance f₁ ≤ available f₁ x := Nat.le_add_right _ _
  have one : 1 + xs.length ≤ Traversal.allowance f₁ := by
    unfold Traversal.allowance DisjointCoreBack.units
    omega
  unfold DisjointCoreBack.Plan.units
  omega

theorem OpenSettlement.charges (edit : PerturbedEdit I K b p xs J G flip)
    (clean : Boundaries job.x) (search : Bridge.Searches job events div)
    (opt : Economy q) (graph : Graph x root g₀) (logic : BareLogical x J G name)
    (run : Join plan)
    (depart : ∀ᶠ τ in levels, ∀ f₁ : First a (middle r) elapsed τ,
      (departures run.qs run.rs).length ≤ 364 * available f₁ x)
    (paid : ∀ᶠ τ in levels, ∃ f₁ : First a (middle r) elapsed τ,
      ∃ _ : Passage f₁ s y events div initial final work,
      ∃ kept old rows count, OpenSettlement q x plan w f₁ kept old rows m γ count) :
    OpenCharges q x (plan.units run.qs run.rs) (Selective.visits w) 99000 γ m := by
  filter_upwards [logic.cert,depart,paid] with τ cert price acc
  obtain ⟨first,d,kept,old,rows,count,change⟩ := acc
  obtain ⟨marked,bill,len⟩ := change.transfer edit clean search opt graph cert d
  exact ⟨first,d,marked,bill,change.bounds edit search run d (price first) len⟩

end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
