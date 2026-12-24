module
public import DCH.Unified.Merger.SpineFront.BlankJob
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

namespace Crossing
open ArchivePath TaggedLane
open FingerTree24Mut (Step)
variable {x : Data} {base g h k f : Heap} {root : ℕ} {tab : IncidentTable}
  {p : Loc} {flip : Bool} {s : State} {ws : Port → Word} {ds : List Job} {d : Job}
  {o : OwnerRec} {z : SiteData} {v : Loc} {ys : List ℕ}

def sweep (flip : Bool) : List Job → Step 124 10
  | [] => .skip
  | d :: ds => .seq (sweep flip ds) (d.step flip)

theorem sweep_exec {lo hi : Loc} (live : ViewGraph x root base g tab)
    (stock : ArchiveState x root h ys) (paths : Routes x p flip tab h)
    (snap : Snapshot x lo p hi root s.reg) (sp : Split s.heap h f) (nil : s.reg 0 = .nil)
    (args : ∀ d ∈ ds, d.slot ∈ slots) :
    ∃ t k, (sweep flip ds).exec s = some t ∧ safeRegs s t ∧ Split t.heap k f ∧
      Blanked h k (effects x p flip tab s.reg ds) := by
  induction ds with
  | nil => exact ⟨s,h,rfl,fun _ _ _ => rfl,sp,Blanked.refl _ (by simp [effects])⟩
  | cons d ds ih =>
    obtain ⟨u,w,go,keep,part,step⟩ := ih (fun _ m => args _ (.tail _ m))
    have path : Routes x p flip tab w :=
      fun v mv a => via_keep live step mv (paths v mv a)
    have same (i : Port) (hi : 30 ≤ i.val) : u.reg i = s.reg i :=
      keep i (by intro e;rw [e] at hi;contradiction) (by intro e;rw [e] at hi;contradiction)
    obtain ⟨t,k,run,save,out,last⟩ := job_exec live.graph (stock_keep live step stock) path snap part
      ((keep _ (by decide) (by decide)).trans nil) same (args d List.mem_cons_self)
    refine ⟨t,k,by rw [sweep,Step.exec,go];exact run,keep.trans save,out,
      (step.trans last).mono (fun i j => ?_)⟩
    simp [effects,or_comm]

def disconnect (flip : Bool) := Step.seq (.clear 0) (sweep flip (jobs slots))

theorem disconnect_runs {lo hi : Loc} (live : ViewGraph x root base g tab)
    (stock : ArchiveState x root h ys) (paths : Routes x p flip tab h)
    (snap : Snapshot x lo p hi root s.reg) (sp : Split s.heap h f) :
    ∃ t k, ((disconnect flip).toRoutine 0).Runs s t 360 s.size ∧
      Snapshot x lo p hi root t.reg ∧ Split t.heap k f ∧
      Blanked h k (effects x p flip tab s.reg (jobs slots)) ∧ slots.map t.reg = slots.map s.reg ∧
      t.reg 4 = s.reg 4 := by
  let u := s.put 0 .nil
  have same (i) (m : i ∈ slots) : u.reg i = s.reg i ∧ u.reg (src i) = s.reg (src i) := by
    have off := (show ∀ i ∈ slots, i ≠ 0 ∧ src i ≠ 0 by decide) _ m
    simp [u,Store.put,off.1,off.2]
  have map : slots.map u.reg = slots.map s.reg := List.map_congr_left fun i m => (same i m).1
  have sn : Snapshot x lo p hi root u.reg :=
    ⟨snap.top,snap.node,fun j m => by rw [(same _ m).1,(same _ m).2];exact snap.links j m,
      fun j m => by rw [(same _ m).1];exact snap.inputs j m,fun i => by rw [map];exact snap.image i⟩
  have args : ∀ d ∈ jobs slots, d.slot ∈ slots := by
    intro d m
    obtain ⟨p,mp,n⟩ := List.mem_flatMap.mp m
    simp at n;rcases n with rfl|rfl|rfl|rfl|rfl|rfl <;> exact mp
  obtain ⟨t,k,ev,keep,part,log⟩ := sweep_exec live stock paths sn sp rfl args
  have full : (disconnect flip).exec s = some t := by rw [disconnect,Step.exec,Step.exec];exact ev
  have fee : (disconnect flip).cost ≤ 360 ∧ (disconnect flip).allocs = 0 := by cases flip <;> decide
  have run := (Step.sound _ 0 full).1
  rw [fee.2,Nat.add_zero] at run
  have hold (i) (m : i ∈ slots) : t.reg i = s.reg i ∧ t.reg (src i) = s.reg (src i) := by
    have off := (show ∀ i ∈ slots, i ≠ 1 ∧ i ≠ 2 ∧ src i ≠ 1 ∧ src i ≠ 2 by decide) _ m
    rw [keep _ off.1 off.2.1,keep _ off.2.2.1 off.2.2.2];exact same i m
  have eq : slots.map t.reg = slots.map s.reg := List.map_congr_left fun i m => (hold i m).1
  refine ⟨t,k,run.mono fee.1 le_rfl,⟨(keep _ (by decide) (by decide)).trans sn.top,
    (keep _ (by decide) (by decide)).trans sn.node,fun j m => by rw [(hold _ m).1,(hold _ m).2];exact snap.links j m,
    fun j m => by rw [(hold _ m).1];exact snap.inputs j m,fun i => by rw [eq];exact snap.image i⟩,
    part,log.mono ?_,eq,keep 4 (by decide) (by decide)⟩
  intro i j
  unfold effects
  apply exists_congr
  intro d
  exact and_congr_right fun m => by unfold effect;rw [(same _ (args _ m)).1]

end Crossing

end DCH.Unified.Merger.SpineFront
