module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SweepRoute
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

open DisjointCoreCreate
variable {S T : Finset Point}
private theorem past_absent {v : SpliceView} (edit : v.Valid S T) : v.old∉T := by
  let A := v.prefixPart++v.leftEnd.toList
  let B := v.rightEnd.toList++v.suffixPart
  have ordered : (A++v.old::B).Pairwise (fun i j : Point => i.1<j.1) := by simpa [A,B,SpliceView.oldList,List.append_assoc] using edit.before.increasing
  have before : v.old∉A := fun mem => ((List.pairwise_append.mp ordered).2.2 v.old mem v.old List.mem_cons_self).false
  have after : v.old∉B := fun mem => ((List.pairwise_cons.mp (List.pairwise_append.mp ordered).2.1).1 _ mem).false
  have fresh : v.old∉v.fresh := fun mem => edit.freshInputs _ mem (upperVertices_subset _ edit.old_vertex)
  intro mem
  have live : v.old∈A++v.fresh++B := by simpa only [A,B,SpliceView.newList,List.append_assoc] using (edit.after.inputs _).mpr mem
  simp only [List.mem_append,before,after,fresh,or_self] at live

theorem survives (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ t in levels, ∀ v ∈ job.x.lane b, v.eval t ∈ upperVertices (edited job t) →
      v ∈ job.data.lane b := by
  filter_upwards [job.ordered,job.pivot_key edit] with t data key
  obtain ⟨ctx,_⟩ := data
  obtain ⟨pre,tail,before,after⟩ := job.post.model.span
  intro v m here
  have ne : v ≠ job.a.pivot := by
    rintro rfl
    apply past_absent ctx.fr.edit
    rw [ctx.old,←(key _ m).mp rfl]
    exact upperVertices_subset _ here
  simp [before] at m
  simp [after]
  tauto

theorem equality (mem : z ∈ stream false job.hist) (edit : PerturbedEdit I K b p xs J G flip)
    (clean : Boundaries job.x) (clear : Refresh.Clear job z east)
    (kind : (boundary z east).kind = .equality) :
    Refresh.NewContact job (boundary z east) := by
  obtain ⟨orig,ok,_⟩ := oldEnd mem clean east
  rw [←job.post.model.other] at orig
  refine ⟨orig,kind,?_⟩
  intro l ml
  obtain ⟨value,nz,flag⟩ := clear
  obtain ⟨t,outer,pre,live,ret⟩ :=
    (job.outer_edge.and (flag.and ((flag.equality kind).and (survives (job:=job) edit)))).exists
  obtain ⟨i,old,_⟩ := pre.1
  obtain ⟨d,now⟩ := live.mpr nz
  cases i with
  | selected => exact Kind.noConfusion (kind.symm.trans old.1)
  | equality e =>
    obtain ⟨u,mu,ma,mb,_⟩ := outer _ mem _ e old
    have same := Option.some.inj ((show (boundary z east).line = some u from mu).symm.trans ml)
    subst u
    cases d with
    | selected => exact Kind.noConfusion (kind.symm.trans now.1)
    | equality =>
      obtain ⟨_,_,u,mu,edge,_⟩ := now
      obtain rfl := Option.some.inj ((show (boundary z east).line = some l from ml).symm.trans mu)
      exact ⟨ret _ ma edge.1,ret _ mb edge.2.1,ok.bare kind _ ml⟩

theorem lineEnds (mem : z ∈ stream false job.hist)
    (kind : (boundary z east).kind = .established)
    (stored : line ∈ (boundary z east).line) :
    line.a ∈ job.data.lane (!b) ∧ line.b ∈ job.data.lane (!b) := by
  obtain ⟨t,input,_,_,_,_,_,order,_⟩ := job.ordered.exists
  obtain ⟨i,j,_,_,_,lo,hi,_⟩ := order.stationary_band mem
  have source := job.line_sources mem (l:=line)
    (by cases east; exact .inl stored;exact .inr stored)
  have matched : (boundary z east).matches t east (if east then j else i) := by
    cases east
    · exact lo
    exact hi
  cases eq : (if east then j else i) with
  | equality =>
    rw [eq] at matched
    exact Kind.noConfusion (kind.symm.trans matched.1)
  | selected c =>
    rw [eq] at matched
    obtain ⟨_,_,l,ml,adj,_⟩ := matched
    obtain rfl := Option.some.inj ((show (boundary z east).line = some l from ml).symm.trans stored)
    have on (v : Loc) (mv : v ∈ job.x.all) (here : v.eval t ∈ upperVertices (oldInner job t)) :
        v ∈ job.data.lane (!b) := by
      rw [job.post.model.other]
      have off : v ∉ job.x.lane b := by
        intro bad
        have hit := List.mem_map_of_mem (f:=Loc.eval t) bad
        rw [show (job.x.lane b).map (Loc.eval t) = _ from (input.cert.directions b).source] at hit
        exact Finset.disjoint_left.mp input.fr.oldDis (upperVertices_subset _ here)
          (List.mem_toFinset.mpr hit)
      cases b <;> simp only [Data.all,List.mem_append,Bool.not_false,Bool.not_true] at mv off ⊢ <;> tauto
    exact ⟨on _ source.1 adj.1,on _ source.2 adj.2.1⟩

end SweepNames

end DCH.Unified.Merger.PhysMergerFinal.Finish
