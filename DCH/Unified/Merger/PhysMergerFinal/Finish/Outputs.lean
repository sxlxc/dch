module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublishProgram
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

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)

namespace Routed

theorem full :
    q.output.reg ∘ kit _ = (written ((atEnd r y final (feeds q.pass)).reg ∘ layout _)
      q.selected.ls q.selected.rs q.selected.low q.selected.high q.selected.t).reg :=
  funext (RegisterMap.inside _ _ _)

theorem keeps : Saved job y (q.output.reg ∘ layout _) := by
  have e : q.output.reg ∘ layout _ = (atEnd r y final (feeds q.pass)).reg ∘ layout _ := by
    funext i
    change q.output.reg (layout _ i) = _
    rw [←kit_below]
    refine (congrFun q.full (below i)).trans ?_
    exact (Banks.left_reg ..).trans ((Banks.left_reg ..).trans (Banks.left_reg ..))
  rw [e];exact stable q.picked y final _

theorem ends :
    q.output.reg ∘ Ends.lane (scratchWidth+(3+N)) = Ends.markers (feeds q.pass) := by
  funext i
  refine (RegisterMap.outside _ _ _ (kit_away _ _ (scan_free _ i))).trans ?_
  exact RegisterMap.inside _ _ _ i

theorem memory : q.output.reg ∘ shelf _ ∘ carry N = savedHull r := by
  funext i
  let j := later (3+N) (Fin.castAdd N i)
  have outside (k : Fin 16) : Ends.lane (scratchWidth+(3+N)) k ≠ spareMap (area (3+N)) j := by
    intro e
    have bad := congrArg Fin.val ((spareMap _).injective e)
    change k.val = 16 + (scratchWidth + i.val) at bad
    omega
  refine (RegisterMap.outside _ _ _ (kit_away _ j (later_free _ _))).trans ?_
  refine (RegisterMap.outside _ _ _ outside).trans ?_
  exact RegisterMap.outside _ _ _ (fun l => separate_sweep _ l j)

theorem carries (m : Remembered h (u p) root (savedHull r)) :
    Remembered h (u p) root (savedHull q.output) := by
  unfold savedHull
  rw [q.memory];exact m

theorem included : Contains q.selected.base q.output.heap := by
  have c := q.selected.batch.scrub.after_
  intro i v rd
  have hit : i ∈ q.selected.base ∪ f := Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some rd))
  have one : (wireFrame q.selected.archive q.selected.base f).lookup i = some v := by
    rw [wireFrame,Finmap.lookup_union_right (fun m => c.blocks _ m hit)]
    exact TieBookWrapper.leftRead rd
  have two := Finmap.mem_of_lookup_eq_some one
  change q.selected.t.heap.lookup i = _
  rw [c.eq,Finmap.lookup_union_right (fun m => c.boxes _ m two),
    Finmap.lookup_union_right (fun m => c.separate _ m two)]
  exact one

theorem archives : ∃ h, q.output.heap.lookup root = some h ∧
    h 4 = front (ArchivePath.archives job.data false) ∧
    h 5 = front (ArchivePath.archives job.data true) := by
  obtain ⟨_,lk,a,b⟩ := job.post.chains.2
  obtain ⟨_,one,two⟩ := q.selected.batch.scrub.batch.changes
  obtain ⟨_,rd,eq⟩ := ((one.fields root).trans (two.fields root)) _ lk
  exact ⟨_,q.included _ _ rd,(eq 4 (by unfold Retiring.body;decide)).trans a,(eq 5 (by unfold Retiring.body;decide)).trans b⟩

theorem disjoint {i : ℕ} (hit : i ∈ job.right) {d : Bool} (l : Choice job d) :
    i ∉ l.cs.map Cut.addr := by
  intro m
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m
  have old : c ∈ job.x.cuts d := (CutList.retained_mem.mp (l.inc mc)).1
  have address : c.addr ∈ Extract.addresses job.x := by
    rw [job.post.interval]
    exact List.mem_append_right _ (List.mem_append_right _ hit)
  obtain ⟨z,mz,addr⟩ := List.mem_map.mp address
  obtain ⟨_,_,_,_,live,ov,_⟩ := job.post.indices
  have site : c.addr ∈ job.x.both.flatMap SiteData.ids :=
    List.mem_flatMap.mpr ⟨z,Extract.in_archive ov mz,by rw [←addr];exact List.mem_cons_self⟩
  have cut : c.addr ∈ (job.x.cuts false ++ job.x.cuts true).flatMap Cut.ids := by
    refine List.mem_flatMap.mpr ⟨c,?_,List.mem_cons_self⟩
    cases d
    · exact List.mem_append_left _ old
    exact List.mem_append_right _ old
  exact (List.nodup_append.mp (List.nodup_cons.mp live.graph.unique).2).2.2
    _ (List.mem_append_right _ cut) _ site rfl

theorem outside {i : ℕ} {tail : List ℕ} (e : job.right = i::tail) :
    ∃ row, q.output.heap.lookup i = some row ∧ row 8 = front tail := by
  have path := job.post.spine.1
  rw [e] at path
  obtain ⟨_,rd,next⟩ := path.head
  have hit : i ∈ job.right := e.symm ▸ List.mem_cons_self
  have rd' := q.selected.batch.scrub.batch.away (disjoint hit _) (disjoint hit _)
  exact ⟨_,q.included _ _ (rd'.trans rd),next⟩

end Routed
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
