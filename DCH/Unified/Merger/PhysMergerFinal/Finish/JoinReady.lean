module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.JoinAfter
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RecordValues
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutPayloadReady
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutInputs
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


theorem blank_records (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div) :
    ∃ c : Records q, c.left = q.selected.low.blank ∧ c.right = q.selected.high.blank := by
  have empty (d : Bool) : Retiring.toRetire b d q.selected.ls q.selected.rs = [] := by
    simp [Retiring.toRetire,Tip.picked,q.selected.choice.lo.nil,q.selected.choice.hi.nil]
  have left := q.selected.choice.west_.idle (empty false)
  have right := q.selected.choice.east_.idle (empty true)
  obtain ⟨pair⟩ := pair_blank (m:=⟨fun _ => .nil,q.selected.wire.heap⟩)
    actual edit q.selected.batch.stored (by simp [Retiring.Exposed,left,right,Retiring.Choice.idle])
  obtain ⟨c,h₁,h₂,_⟩ := records q edit search pair
  exact ⟨c,h₁,h₂⟩

def Context.registers (ctx : Context q) :=
  RegisterMap.words Repair.sweepSlot (regs q) (Margin.payload ctx.book)

theorem Context.sweep (ctx : Context q) :
    ctx.registers q ∘ Repair.sweepSlot = Margin.payload ctx.book :=
  funext (RegisterMap.inside _ _ _)

private theorem other {m n k} (f : Fin m ↪ Fin n) (g : Fin k ↪ Fin n) (a b)
    (dis : ∀ i j, f j ≠ g i) : RegisterMap.words f a b ∘ g = a ∘ g :=
  funext fun i => RegisterMap.outside f a b (dis i)

theorem Context.patch (ctx : Context q) :
    ctx.registers q ∘ Repair.patchSlot = regs q ∘ Repair.patchSlot :=
  other Repair.sweepSlot Repair.patchSlot (regs q) (Margin.payload ctx.book) (fun i j => (Repair.sweep_patch j i).symm)

theorem Context.memo (ctx : Context q) :
    ctx.registers q ∘ Repair.slot = Repair.memo q.selected.ls q.selected.rs ∘ Repair.slot :=
  Eq.trans (other Repair.sweepSlot Repair.slot (regs q) (Margin.payload ctx.book) Repair.sweep_memo) (regs_tip q)

theorem Context.service (ctx : Context q) :
    ctx.registers q ∘ Repair.serviceSlot = notes q :=
  Eq.trans (other Repair.sweepSlot Repair.serviceSlot (regs q) (Margin.payload ctx.book) Repair.sweep_service) (notes_eq q)

@[simp] theorem Context.original_registers :
    (Context.original q).registers q = regs q := by
  funext i
  by_cases hit : ∃ j, Repair.sweepSlot j = i
  · obtain ⟨j,rfl⟩ := hit
    have field := congrFun ((Context.original q).sweep q) j
    change _ = Margin.payload (fun _ => .nil) j at field
    rw [Margin.payload_blank] at field
    refine field.trans (Eq.symm ?_)
    unfold regs
    refine (RegisterMap.outside Repair.serviceSlot _ _ (fun k => (Repair.sweep_service k j).symm)).trans ?_
    unfold Repair.withLog
    refine (RegisterMap.outside Repair.patchSlot _ _ (Repair.sweep_patch j)).trans ?_
    exact RegisterMap.outside Repair.slot _ _ (fun k => (Repair.sweep_memo k j).symm)
  exact RegisterMap.outside Repair.sweepSlot _ _ (not_exists.mp hit)

variable {ctx : Context q}

theorem clean_join (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (c : Records q ctx) (l : c.left = q.selected.low.blank) (r : c.right = q.selected.high.blank)
    (prep : Finish.Prepared.Execution c.plan (Repair.words (logWords q)))
    (sites : CutSetup job (q.selected.ls 5) (q.selected.rs 5) c.plan ctx.book)
    (saved : CutUndo.Saved job (Repair.cuts (logWords q))) :
    ∃ a : Join c.plan, regs q ∘ Repair.patchSlot = a.log ∧ a.book = ctx.book ∧
      Nonempty (CleanJoin job q.selected.ls q.selected.rs c.plan a) := by
  obtain ⟨lo,hi,lane,pair,w,e,wl,er,dis,win,read⟩ := c
  change lo = _ at l
  change hi = _ at r
  subst lo hi
  have batch := ctx.batch
  have ch := q.selected.choice
  obtain ⟨a,eq,joined⟩ := sites.join (log:=logWords q) prep saved
    (fun _ _ _ done => batch.cut_input actual edit wl er pair done)
    (fun _ _ _ done => batch.targets_live actual edit wl er ch.west_ ch.east_ done)
  exact ⟨a,(regs_log q).trans ((Repair.recorded ..).trans eq.symm),joined⟩

theorem prepared_commit {book : Indexing.Old.Journal} {i : ℕ} {log : Repair.Journal} {g k : Heap}
    (match_ : regs q ∘ Repair.patchSlot = log)
    (journal : book = ctx.book)
    (done : Repair.Transition flip i (Repair.memo q.selected.ls q.selected.rs) g k) :
    Repair.PreparedCommit log book flip i (ctx.registers q) g k := by
  obtain ⟨u,j,run,link,heap⟩ := done
  subst book
  refine ⟨(ctx.patch q).trans match_,ctx.sweep q,u,j,?_,link,heap⟩
  unfold Repair.Executed
  rw [ctx.memo]
  exact run

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
