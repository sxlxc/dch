module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossPartner
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossProjection
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossSurvivor
import Mathlib.Tactic

/-! Installing shortcut and incident metadata preserves the supporting edges of each mixed hull link. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate SpineCore DisjointCoreWindow
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

open DisjointCoreCreate.Relabel DCH.Merger PerturbCmp Filter DisjointCoreFront
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
namespace ArchiveNames
variable {x : Data} {root : ℕ} {h g k : Heap} {i : ℕ} {b d : Bool}
  {z y : SiteData} {s : List SiteData} {r : Row} {ns : List ℕ}
  {tab : IncidentTable} {j : Fin 10} {o : OwnerRec}

variable {τ : Params} {A B I J : Inputs} {left right : Line} {v : Loc} {w : Data}

theorem Supports.incident (a : Supports x z o left right) {tags : Links}
    (layout : ∀ d, w.lane d = (x.lane d).map (loc tags)) :
    Supports w (Incident.site tags z) (Incident.owner tags o)
      (Incident.line tags left) (Incident.line tags right) := by
  refine ⟨by simp [Incident.site,Incident.bound,a.lo],by simp [Incident.site,Incident.bound,a.hi],
    a.low,a.high,a.side,by simp [Incident.site,a.empty],
    congrArg (loc tags) a.west,congrArg (loc tags) a.east,congrArg (loc tags) a.lb,
    congrArg (loc tags) a.ra,?_,?_⟩
  · rw [layout];exact Incident.adjacent tags a.pairs.left
  rw [layout];exact Incident.adjacent tags a.pairs.right

theorem recorded_partner {tags : Links}
    (project : DisjointCoreCreate.Bridge.Projection w I J τ)
    (layout : ∀ d, w.lane d = (x.lane d).map (loc tags))
    (z' : SiteData) (own : z.owner = some o) (m : z' = Incident.site tags z)
    {o' : OwnerRec} (own' : z'.owner = some o')
    (recorded : Crossing w z') (live : Codec.OnHull o τ J)
    (s : Supports x z o left right) :
    DisjointCoreCreate.Bridge.OwnerAt w z' o' := by
  subst z'
  obtain rfl : Incident.owner tags o = o' := Option.some.inj
    ((show (Incident.site tags z).owner = some (Incident.owner tags o) by
      simp [Incident.site,own]).symm.trans own')
  obtain ⟨pl,pr,_⟩ := recorded.owners _ own'
  exact (s.incident layout).partner own' project ⟨pl,pr⟩ live

end ArchiveNames
end DCH.Unified.Merger.PhysMergerFinal.Finish
