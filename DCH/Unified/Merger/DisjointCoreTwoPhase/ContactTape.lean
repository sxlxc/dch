module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ArchivePlan
public import DCH.Unified.Merger.DisjointCoreTwoPhase.DividerDomain
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open GuardWindowBridge Schedule PerturbCmp Filter Emit
open scoped Classical

variable {τ : Params} {I J : Inputs} {K G : Finset Point} {side flip : Bool}
    {pivot : Point} {L : List Point} {x : Data} {opened : List SiteData} {csp : ℕ}
    {w : GeometricWindow τ I J K G side pivot L flip x opened}

/-- Trace the tickets back to Phase I handles. Repeated occurrences of a
handle must refer to a common separator. Retained handles can be reissued. -/
structure ContactTape (plan : w.model.Plan csp) (raw : List Event) (f : Word → Point) : Prop where
  column : ∀ e ∈ raw, (label f e).1 = e.query.z.evalX τ
  interval : ∀ e ∈ raw, (label f e).1 ∈ Set.Icc w.model.p.point.1 w.model.q.point.1
  traced : ∀ e ∈ raw, ∃ a ∈ plan.raw.flatMap SiteBand.handles, a.point = label f e
  emitted : ∀ a ∈ plan.raw.flatMap SiteBand.handles, a.point ∉ (painted τ I K).equalities →
    ∃ e ∈ raw, label f e = a.point
  order : raw.Pairwise (fun a b => (label f b).1 ≤ (label f a).1)
  shared : Coherent f raw
  reissued : ((raw.map (label f)).toFinset.filter (· ∈ (painted τ I K).equalities)).card ≤ 6

theorem ContactTape.occurrences {plan : w.model.Plan csp} {raw : List Event} {f : Word → Point}
    (tape : ContactTape (w:=w) plan raw f) :
    Occurrences raw τ (painted τ I K) (painted τ J G) := by
  let marks := (raw.map (label f)).toFinset
  have sound (u : Point) (m : u ∈ marks) : u ∈ (painted τ J G).equalities := by
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    rw [Inputs.equalities_sides _ side]
    exact (plan.contacts _ (tape.interval _ mem)).mp (tape.traced _ mem)
  refine ⟨f,marks.filter (· ∈ (painted τ I K).equalities),_,_,
    fun e m => ⟨tape.column _ m,tape.interval _ m⟩,tape.order,tape.shared,?_,
    fun u m => sound u (Finset.mem_filter.mp m).1,tape.reissued⟩
  ext u
  constructor
  · intro mem
    by_cases old : u ∈ (painted τ I K).equalities
    · exact .inr (Finset.mem_filter.mpr ⟨mem,old⟩)
    exact .inl ⟨sound _ mem,old⟩
  rintro (fresh | old)
  · have mem := fresh.1
    rw [Inputs.equalities_sides _ side] at mem
    obtain ⟨a,ha,eq⟩ := (plan.contacts _ (w.covers _ fresh)).mpr mem
    obtain ⟨e,m,hit⟩ := tape.emitted a ha (eq.symm ▸ fresh.2)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,m,hit.trans eq⟩)
  exact (Finset.mem_filter.mp old).1

end DCH.Unified.Merger.DisjointCoreTwoPhase
