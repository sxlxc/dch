module
public import DCH.Unified.Merger.PhysMergerFinal.Border.SpineExact
public import DCH.Unified.Merger.SpineCore.PinInput
public import DCH.Unified.Merger.DisjointCoreCreate.IncidentSite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineCore.Init SpineCore.Init.Axis SpineCore.Init.Cross TwoPhaseEngine
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Sequence
variable {x y : Data} {τ : Params} {I A : Inputs} {c : Columns}
  {d e f : Bool} {a b : ℝ} {z : SiteData} {us vs xs ys zs : List SiteData}
  {rows : List (Bool × SiteData)}

open PhysMergerStep Overlay Historical Exchange
variable {S T : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable S} {other : CandidateTable T} {p q : SiteEnd S T H}
  {bs : List (SiteBand S T H)} {sta edit : List SiteData}
open DisjointCoreCreate Relabel Incident
variable {links : Relabel.Links} {high : Bool} {bound_ : BoundRec}

/-- Changing a shortcut family does not affect the column obtained from
a common raw edge descriptor. -/
theorem same_coord {U : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (gp' : GeneralPosition (S ∪ U : Finset Point)) (dis' : Disjoint S U)
    {u : SiteEnd S T H} {v : SiteEnd S U K} (a : bound_.matches τ high u) (c : bound_.matches τ high v) :
    u.point.1 = v.point.1 := by
  cases u <;> cases v
  case selected.selected =>
    exact congrArg Prod.fst (a.2.1.symm.trans c.2.1)
  case selected.equality => exact (Kind.noConfusion (a.1.symm.trans c.1))
  case equality.selected => exact (Kind.noConfusion (a.1.symm.trans c.1))
  case equality.equality e f =>
    obtain ⟨_,left,l,ml,al,onl⟩ := a
    obtain ⟨_,right,r,mr,ar,onr⟩ := c
    obtain rfl := Option.some.inj ((show bound_.line = some l from ml).symm.trans mr)
    have pair : (e.l,e.r) = (f.l,f.r) := by
      by_contra ne
      have eq := left.symm.trans right
      have x := e.edge.2.2.1
      have y := f.edge.2.2.1
      rcases edges_ordered upperVertex_x_injective e.edge f.edge ne with p|p <;>
        cases high <;> simp at eq <;> simp only [eq] at x p <;> linarith
    have s := (Compare.equality_x gp dis e al onl).2
    rw [(Prod.mk.inj pair).1,(Prod.mk.inj pair).2] at s
    exact s.symm.trans (Compare.equality_x gp' dis' f ar onr).2


theorem retag_exit {l : Line} {pt : Point} (src : l.exitAt τ pt) :
    (line links l).exitAt τ pt := by
  obtain ⟨u,mem,src⟩ := src
  refine ⟨loc links u,by simp [line,show l.hitA = some u from mem],?_⟩
  cases h : l.hitB <;> rw [h] at src <;> simp only [line,h,Option.map] <;> exact src

theorem retag_match (src : bound_.matches τ high p) :
    (bound links bound_).matches τ high p := by
  cases p with
  | equality e =>
    obtain ⟨kind,vertex,l,mem,adj,hit⟩ := src
    exact ⟨kind,vertex,line links l,by simp [Incident.bound,show bound_.line = some l from mem],adj,hit⟩
  | selected u =>
    obtain ⟨kind,vertex,l,mem,adj,eq,hit⟩ := src
    exact ⟨kind,vertex,line links l,by simp [Incident.bound,show bound_.line = some l from mem],
      adj,eq,retag_exit hit⟩

def through (k : Columns) (tags : Relabel.Links) : Columns :=
  ⟨fun z => k.lo (site tags z),fun z => k.hi (site tags z)⟩

theorem reflects_prior (m : Model τ A I x c)
    (mem : ∀ z ∈ xs, site links z ∈ History.plain x d) :
    Reflects τ (A.side d).toFinset (A.side (!d)).toFinset H xs (through c links) := by
  intro z mz p q lo hi
  have gp : GeneralPosition ((A.side d).toFinset ∪ (A.side (!d)).toFinset : Finset Point) := by
    cases d
    · exact m.pad.general
    rw [Finset.union_comm];exact m.pad.general
  have dis : Disjoint (A.side d).toFinset (A.side (!d)).toFinset := by
    cases d; exact m.pad.apart;exact m.pad.apart.symm
  obtain ⟨u,v,left,right⟩ := Pin.matches_of_mem m.cert m.pad.legal (mem z mz)
  have refl : Reflects τ (A.side d).toFinset (A.side (!d)).toFinset (x.family τ (!d))
      (History.plain x d) c := by
    cases d; exact m.shape.bounds true; exact m.shape.bounds false
  obtain ⟨one,two⟩ := refl _ (mem z mz) u v left right
  exact ⟨one.trans (same_coord gp dis gp dis left (retag_match lo)),
    two.trans (same_coord gp dis gp dis right (retag_match hi))⟩

end Sequence

end DCH.Unified.Merger.PhysMergerFinal.Border
