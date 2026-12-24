module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SweepLines
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SweepTouch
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

open Refine Overlay CertRefine PhysMergerStep
open Launch (oldInner oldOuter edited family End)
open CutList
namespace SweepNames

variable {z z' y' : SiteData} {east : Bool} {line : Line} {v w : Loc}

open DisjointCoreCreate Start.Fixed

theorem retained (mem : z ∈ stream false job.hist) (edit : PerturbedEdit I K b p xs J G flip)
    (clean : Boundaries job.x) (clear : Refresh.Clear job z east)
    (kind : (boundary z east).kind = .established) (ml : line ∈ (boundary z east).line)
    (no : ∀ a d, pair (job.lo :: (job.vs ++ [job.hi])) a d →
      Safe job.data b line east a d ≠ true) :
    ∃ v, line.hitA = some v ∧ Wing.RayHit job.data b v line.hitB line.route := by
  obtain ⟨value,nz,flag⟩ := clear
  have stored : (boundary z east).line = some line := ml
  have check : Checked job z east z := .inr ⟨kind,line,stored,.inl ⟨rfl,no⟩⟩
  obtain ⟨_,⟨i,matched,_⟩,_⟩ := flag.exists
  have live : ∃ v, line.hitA = some v := by
    cases i with
    | equality => exact Kind.noConfusion (kind.symm.trans matched.1)
    | selected =>
      obtain ⟨_,_,u,mu,_,_,v,mv,_⟩ := matched
      cases Option.some.inj (stored.symm.trans mu)
      exact ⟨v,mv⟩
  obtain ⟨v,mv⟩ := live
  obtain ⟨_,_,post⟩ := job.post.slab
  obtain ⟨_,_,_,graph,_⟩ := post.input
  obtain ⟨_,ok,source⟩ := oldEnd mem clean east
  have old := oldRoute (List.nodup_cons.mp graph.graph.unique).2 ok kind ml
    (source _ ml) (v:=v) mv (fun _ mw => old_oriented job mem kind ml mv mw)
  obtain ⟨t,bit,now,hit⟩ := (flag.and ((flag.current nz check).and (keep edit old mv no))).exists
  obtain ⟨i,before,_⟩ := bit.1
  obtain ⟨e,after,_⟩ := now _ before
  cases e with
  | equality => exact Kind.noConfusion (kind.symm.trans after.1)
  | selected c =>
    obtain ⟨_,_,u,mu,edge,org,last⟩ := after
    cases Option.some.inj (stored.symm.trans mu)
    exact ⟨v,mv,hit c edge (by cases east <;> exact org) last⟩

theorem inherit_end (edit : PerturbedEdit I K b p xs J G flip)
    (clean : Boundaries job.x) {d : BoundRec} (start : Inherited job east d) :
    EndAt job.data (!b) d := by
  obtain ⟨u,k,check,draw,rfl⟩ := start
  have stationary {e : BoundRec} (new : Refresh.NewContact job e) :
      EndAt job.data (!b) e := by
    left
    unfold ContactAt
    rw [Bool.not_not]
    exact new
  have same (eq : (boundary u east).kind = .equality) : k = u := by
    rcases check with ⟨_,rfl⟩|⟨bad,_⟩
    · rfl
    exact Kind.noConfusion (eq.symm.trans bad)
  rcases draw with new|⟨z,m,eq,clear⟩
  · rw [same new.2.1]
    exact stationary new
  by_cases eqKind : (boundary u east).kind = .equality
  · rw [same eqKind,←eq]
    exact stationary (equality m edit clean clear (by rw [eq]; exact eqKind))
  have old : (boundary u east).kind = .established :=
    (check.resolve_left (fun h => eqKind h.1)).1
  have kind := check.kind.trans old
  have rev := check.revision
  rw [←eq] at rev
  obtain ⟨start,l,ml,action⟩ := rev kind
  have vertex : (boundary k east).vertex ∈ job.data.lane (!b) := by
    rw [job.post.model.other,check.vertex,←eq]
    exact (oldEnd m clean east).1
  have ends := lineEnds m start ml
  right
  rw [Bool.not_not]
  rcases action with ⟨same,no⟩|⟨a,d,step,update⟩
  · refine ⟨kind,⟨vertex,?_⟩,?_⟩
    · intro t mt
      cases Option.some.inj (same.symm.trans mt)
      exact ends
    intro t mt
    cases Option.some.inj (same.symm.trans mt)
    exact retained m edit clean clear start ml no
  refine ⟨kind,⟨vertex,?_⟩,?_⟩
  · intro t mt
    cases Option.some.inj (update.symm.trans mt)
    exact ends
  intro t mt
  cases Option.some.inj (update.symm.trans mt)
  obtain ⟨pre,tail,_,now⟩ := job.post.model.span
  refine ⟨a,rfl,.edge ?_⟩
  obtain ⟨l,r,seq⟩ := step
  exact ⟨pre ++ l,r ++ tail,by
    rw [show job.data.lane b = pre ++ (job.lo :: (job.vs ++ [job.hi])) ++ tail by simp [now],seq]
    simp⟩

theorem initial_names (d : Passage first s y events div initial final work)
    (edit : PerturbedEdit I K b p xs J G flip) (clean : Boundaries job.x) :
    References job.data (!b) d.result.sta ∧ References job.data b d.result.edit :=
  names d (input first (fun _ _ => inherit_end edit clean))

end SweepNames

end DCH.Unified.Merger.PhysMergerFinal.Finish
