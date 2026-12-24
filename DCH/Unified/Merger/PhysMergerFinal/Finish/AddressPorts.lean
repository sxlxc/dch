module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PortRecovery
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexedEdges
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

namespace Boundary
open SpineFront Extract

theorem on_side (job : Work root I J K G u b flip p xs h f src out) {z : SiteData}
    (mem : z.addr ∈ job.l ++ job.right) (pos : z ∈ spine job.x) :
    z ∈ job.data.both := by
  obtain ⟨_,_,_,_,live,ov,_⟩ := job.post.indices
  have nd := SpineBack.unique live.origin.choose_spec.1
  rw [job.post.interval] at nd
  have off : z.addr ∉ ids job.rows := by
    intro hit
    rcases List.mem_append.mp mem with u|v
    · exact (List.nodup_append.mp nd).2.2 _ u _ (List.mem_append_left _ hit) rfl
    exact (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.2 _ hit _ v rfl
  have pl : z ∈ History.plain job.x z.polarity := by rw [←ov.streams];simp [pos]
  have n : z ∈ job.data.both.filter (fun z => z.owner.isNone) := by
    rw [job.post.plain]
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨Extract.in_archive ov pos,decide_eq_true off⟩,
      (List.mem_filter.mp pl).2⟩
  exact (List.mem_filter.mp n).1

theorem unique_addr (job : Work root I J K G u b flip p xs h f src out) :
    (job.x.all.map Loc.addr).Nodup := by
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  have uniq := (List.nodup_append.mp (List.nodup_cons.mp live.graph.unique).2).1
  exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp uniq).1).1).1

def face (east : Bool) (z : SiteData) := if east then z.lo else z.hi
def detects (east : Bool) (opt : Option SiteData) (v : Loc) :=
  ∃ z ∈ opt, (face east z).kind = .equality ∧ (face east z).vertex.addr = v.addr

theorem by_addr (first : First a target elapsed τ)
    (pad : TieBookWrapper.Padded I (painted τ I K)) {v : Loc}
    (m : v ∈ job.x.all) {opt : Option SiteData} (sub : ∀ z ∈ opt, z ∈ job.data.both) (east : Bool) :
    detects east opt v ↔
      ∃ z ∈ opt, (face east z).kind = .equality ∧ (face east z).vertex.eval τ = v.eval τ := by
  apply exists_congr
  intro z
  apply and_congr_right
  intro mz
  obtain ⟨d,md⟩ := DisjointCoreCreate.Log.group (sub z mz)
  have cl := job.post.residents d z md
  have hit : (face east z).vertex ∈ job.x.all := by
    cases east
    · exact cl.hi.1
    exact cl.lo.1
  apply and_congr_right
  intro _
  exact ⟨fun eq => congrArg (Loc.eval τ) (List.inj_on_of_nodup_map (unique_addr job) hit m eq),
    fun eq => congrArg Loc.addr (IndexedHull.eval_injective pad first.pass.ctx.cert hit m eq)⟩

end Boundary

end DCH.Unified.Merger.PhysMergerFinal.Finish
