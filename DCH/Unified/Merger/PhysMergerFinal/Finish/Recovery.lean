module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Stable
public import DCH.Unified.Merger.PhysMergerFinal.Resume
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Rebuilt
import Mathlib.Tactic

/-! Read the exterior links and the original shortcut history from
the very same front result whose splitter queue was classified. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

open SpineFront

variable {P : Invariant} {d : Directory} {root : ℕ} {I J : Inputs} {K G : Finset Point}
  {side flip : Bool} {q : Point} {L : List Point} {u u' : Name} {p : Plan}
  {k front phase : ℕ} {h f : Heap} {w : SpineBack.Window} {s out : Start.Memory}
  {job : Start.Work root I J K G u side flip q L h f s out}


def saved {root : ℕ} {I J : Inputs} {K G : Finset Point}
    {u : Name} {side flip : Bool} {q : Point} {L : List Point}
    {h f : Heap} {s out : Start.Memory}
    (job : Start.Work root I J K G u side flip q L h f s out) :=
  low (core (frontBase job.t))

theorem handoff (left : w.left = job.l) (right : w.right = job.right)
    (fresh : Extract.line p.frame w.fresh) :
    Handoff w (saved job) root job.ext p.frame := by
  have bank := job.post.saved
  exact ⟨bank.rootPtr,by rw [left]; exact bank.before,by rw [right]; exact bank.after,
    by rw [left,right]; exact job.post.spine,fresh⟩

theorem canonicalBefore (job : Start.Work root I J K G u side flip q L h f s out) :
    ∃ prior, HistoricalLayout job.x root I K u prior := by
  obtain ⟨_,_,sl⟩ := job.post.slab
  exact HistoricalLayout.of_slab sl

theorem before (job : Start.Work root I J K G u side flip q L h f s out) :
    HistoricalLayout job.x root I K u (canonicalBefore job).choose :=
  (canonicalBefore job).choose_spec

theorem before_input (job : Start.Work root I J K G u side flip q L h f s out)
    (rep : SpineCoreRep d root I K u k h) : HistoricalLayout job.x root I K u h := by
  obtain ⟨_,_,sl⟩ := job.post.slab
  exact ⟨sl.full (.of_rep rep),sl.logical,sl.header⟩

/-- Test only the old cuts that actually survived, and only when a defining
point is missing. The inherited alternative applies at unchanged triples. -/
def Tests (x z : Data) (I J : Inputs) (K G : Finset Point) : Prop :=
  ∀ d, ∀ c ∈ z.cuts d,
    ¬(c.left.point ∈ source J G d ∧ c.right.point ∈ source J G d) →
    ∀ v ∈ x.cuts d, c.left.point = v.left.point → c.right.point = v.right.point →
    InheritedOrChecked I J K G d v

theorem Tests.chords {x z : Data} {u : Name}
    (logic : Logical z J G u) (now : ∀ d, Chords z d) : Tests x z I J K G := by
  intro d c mc missing
  exact (missing (by rw [←logic.sources];exact now d c mc)).elim

theorem recover_history {z : Data} (past : Historical job.x I K)
    (edit : PerturbedEdit I K side q L J G flip)
    (next : Logical z J G u') (valid : ∀ v ∈ z.all, wellFormedTag v.point)
    {qs rs} (done : Rebuilt p qs rs)
    (renew : ∀ᶠ τ in levels,
      DisjointCoreBack.Renewal p job.x z (painted τ I K) (painted τ J G) τ)
    (tests : Tests job.x z I J K G) : Historical z J G := by
  obtain ⟨_,_,sl⟩ := job.post.slab
  apply past.renew sl job.post.model edit next
  apply past.renewal_of_checks job.post.model
  intro d c mc
  by_cases live : c.left.point ∈ source J G d ∧ c.right.point ∈ source J G d
  · exact .inl live
  obtain ⟨v,mv,l,r⟩ := ((origins job.post.model sl.logical next valid done renew) d c mc).resolve_left live
  obtain ⟨a,ma,_,west,east⟩ := job.post.model.cuts d v mv
  have checked := tests d c mc live a (CutList.retained_mem.mp ma).1
    (by rw [l,west]) (by rw [r,east])
  refine .inr ⟨v,mv,l,r,?_⟩
  simpa only [InheritedOrChecked,CutList.Above,Cut.symbolic,west,east] using checked

theorem recover_tips {z : Data} (past : TipHistory job.x I K)
    (edit : PerturbedEdit I K side q L J G flip)
    (next : Logical z J G u') (valid : ∀ v ∈ z.all, wellFormedTag v.point)
    {qs rs} (done : Rebuilt p qs rs)
    (renew : ∀ᶠ τ in levels,
      DisjointCoreBack.Renewal p job.x z (painted τ I K) (painted τ J G) τ) :
    TipHistory z J G := by
  obtain ⟨_,_,sl⟩ := job.post.slab
  refine ⟨fun b => ?_⟩
  have history := job.post.model.historical sl edit (past.history b)
  apply history.renew ((next.sources _).trans (job.post.model.src _).symm)
  intro c mc u mu
  rcases origins job.post.model sl.logical next valid done renew b c mc with fresh|⟨v,mv,l,r⟩
  · left
    rw [next.sources]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mu
    rcases mu with rfl|rfl
    · exact fresh.1
    exact fresh.2
  exact .inr ⟨v,mv,by rwa [l,r] at mu⟩

theorem recover {z : Data} (ready : StrongReady P d root I K u k h)
    (edit : PerturbedEdit I K side q L J G flip)
    (next : Logical z J G u') (valid : ∀ v ∈ z.all, wellFormedTag v.point)
    {qs rs} (done : Rebuilt p qs rs)
    (renew : ∀ᶠ τ in levels,
      DisjointCoreBack.Renewal p job.x z (painted τ I K) (painted τ J G) τ)
    : TipHistory z J G :=
  recover_tips (job:=job) (ready.history (before_input job ready.rep)) edit next valid done renew

end DCH.Unified.Merger.PhysMergerFinal.Finish
