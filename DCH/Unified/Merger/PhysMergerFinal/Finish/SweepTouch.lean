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

open Start.Fixed DisjointCoreCreate.Anchors ColumnRay
variable {a d : Loc} {rt : Option ℕ}
theorem touch (edit : PerturbedEdit I K b p xs J G flip)
    (old : Wing.RayHit job.x b a (some d) rt) (first : a ∈ line.hitA) (last : d ∈ line.hitB) :
    ∀ᶠ τ in levels, ∀ v ∈ upperClosure (edited job τ), v ∉ edited job τ → line.exitAt τ v →
      Wing.RayHit job.data b a (some d) rt ∨ InSlice job τ v := by
  obtain ⟨_,_,pre⟩ := job.post.slab
  filter_upwards [job.ordered,job.pivot_key edit,TieBookWrapper.padded pre.logical.legal K,
    job.post.expiry] with τ ord key pad expiry
  obtain ⟨ctx,_⟩ := ord
  have dir : Direction τ (painted τ I K) job.x b := ctx.cert.directions b
  intro v live off hit
  cases old with
  | edge edge =>
    obtain ⟨l,r,path,now⟩ := job.post.model.span
    by_cases bad : a = job.a.pivot ∨ d = job.a.pivot
    · have adj := DisjointCoreCreate.Bridge.Consecutive.eval (p:=a) (q:=d) edge
        (dir.source.trans (pad.legal.side_canonical b))
      have pivot := (key job.a.pivot (by simp [path])).mp rfl
      right
      apply raw_touch ctx.fr.edit ctx.fr.left ctx.fr.right ctx.fr.shrink adj _
        (meet_on hit first last adj.2.2.1) live off
      rw [ctx.old,←pivot]
      exact bad.imp (congrArg _) (congrArg _)
    left
    rw [not_or] at bad
    refine .edge ?_
    rw [now]
    exact away_pair (l ++ [job.lo]) (job.hi::r) _ bad.1 bad.2
      (by simpa only [DisjointCoreCreate.Bridge.Consecutive,path,List.append_assoc,List.cons_append,List.nil_append] using edge)
  | @cut k mk =>
    by_cases gone : k ∈ SpineFront.obsolete job.x b job.a job.lo job.hi flip xs
    · rw [expiry] at gone
      obtain ⟨_,cut,ev,inactive⟩ := Finset.mem_filter.mp gone
      have member : cut ∈ family job τ := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨k,mk,ev⟩)
      have lt := dir.valid k mk
      obtain rfl := Option.some.inj (ev.symm.trans
        (SymbolicCreate.SymShortcut.evalOption_eq_some (s:=k.symbolic) (t:=τ) (sc:=⟨_,_,lt⟩) rfl rfl))
      exact .inr (expired_touch ctx.fr.edit ctx.fr.left ctx.fr.right ctx.fr.shrink
        (dir.active _ member).1 inactive (meet_on hit first last lt) live off)
    have retained : k ∈ retainedCuts job.x b (SpineFront.obsolete job.x b job.a job.lo job.hi flip xs) b := by
      simp [retainedCuts,mk,gone]
    have mem : (k.addr,k.left,k.right) ∈
        (job.data.cuts b).map (fun c => (c.addr,c.left,c.right)) := by
      rw [job.post.model.retained]
      exact List.mem_map_of_mem retained
    obtain ⟨u,mu,eq⟩ := List.mem_map.mp mem
    simp only [Prod.mk.injEq] at eq
    rw [←eq.1,←eq.2.1,←eq.2.2]
    exact .inl (.cut mu)

theorem terminal (job : Start.Work root I J K G u b flip p xs h f src out) :
    (job.data.lane b).head? = (job.x.lane b).head? ∧
    (job.data.lane b).getLast? = (job.x.lane b).getLast? := by
  obtain ⟨pre,tail,before,after⟩ := job.post.model.span
  rw [before,after]
  constructor
  · cases pre <;> rfl
  rw [show pre ++ job.lo :: job.a.pivot :: job.hi :: tail =
    (pre ++ [job.lo,job.a.pivot]) ++ job.hi :: tail by simp]
  simp only [List.getLast?_append,List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
  rfl

theorem keep (edit : PerturbedEdit I K b p xs J G flip)
    (old : Wing.RayHit job.x b v line.hitB line.route) (m : v ∈ line.hitA)
    (no : ∀ a d, pair (job.lo :: (job.vs ++ [job.hi])) a d →
      Safe job.data b line east a d ≠ true) :
    ∀ᶠ τ in levels, ∀ q : PointCertificate (oldInner job τ) (edited job τ) (family job τ),
      Adjacent (upperVertices (oldInner job τ)) (line.a.eval τ) (line.b.eval τ) →
      (endpoint east line.a line.b).eval τ = q.origin →
      line.exitAt τ (facing q east) → Wing.RayHit job.data b v line.hitB line.route := by
  cases last : line.hitB with
  | none =>
    rw [last] at old
    generalize line.route = rt at old ⊢
    cases old with
    | wall ends =>
      filter_upwards with τ
      intro q _ _ _
      apply Wing.RayHit.wall
      rw [(terminal job).1,(terminal job).2]
      exact ends
  | some d =>
    rw [last] at old
    filter_upwards [touch (job:=job) edit old m last,rejected job no] with τ now off
    intro q edge org hit
    have ban := off q edge org
    exact (now _ (raw q east) ban.1 hit).resolve_right ban.2

end SweepNames

end DCH.Unified.Merger.PhysMergerFinal.Finish
