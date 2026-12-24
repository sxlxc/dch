module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OuterBeside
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
namespace OwnerPatch
open SpineCore.Init SpineCore.Init.Cross Set
open TieBookWrapper (Row)
variable {x : Data} {root : ℕ} {base g h : Heap} {tab : IncidentTable}
  {I A : Inputs} {K : Finset Point} {name : Name} {τ : Params} {c : Columns}
  {o : OwnerRec} {d high : Bool} {z y : SiteData} {us vs zs : List SiteData}

open DisjointCoreCreate
open DisjointCoreCreate.Incident (site)
open DisjointCoreCreate.Relabel (Links loc)
variable {X : Data} {r : ℕ} {v : OwnerRec} {t : IncidentTable} {y₀ : Name}
  {J : Inputs} {G : Finset Point} {base' g' : Heap} {tags : Links}
  {l r' ms a b : List SiteData}

theorem source_map (tags : Links) (d : Bool) (z : SiteData) :
    sourceOf d (site tags z) = (sourceOf d z).map (loc tags) := by
  cases d <;> simp [sourceOf,Pin.edge,site,Incident.bound,Incident.line,fromLine,
    Option.map_map,Function.comp_def,apply_ite] <;> grind

theorem relay (live : LiveGraph x root base g tab) (logic : Logical x I K name)
    (now : LiveGraph X r base' g' t) (nlogic : BareLogical X J G y₀)
    (mo : o ∈ owners x) (mv : v ∈ owners X)
    (mz : z ∈ spine x) (fresh : site tags z ∈ spine X)
    (same : (o.src (!d)).addr = (v.src (!d)).addr)
    (hit : Cross.target t d (site tags z) = some v.addr) :
    Cross.target tab d z = some o.addr := by
  have cur := (slot_iff now nlogic fresh mv d).mp hit
  rw [source_map] at cur
  obtain ⟨w,e,key⟩ := Option.map_eq_some_iff.mp cur
  have old := source_mem live mz e
  obtain ⟨s,ms,own⟩ := List.mem_filterMap.mp mo
  have src := (owner_access live.graph ms own).2.2 (!d)
  rw [slot_iff live logic.bare mz mo,e]
  exact congrArg some (Indexing.graph_inj live.graph old src
    ((congrArg Loc.addr key).trans same.symm))

theorem Beside.transfer (outside : Beside (site tags) us ms vs l r' a b)
    (live : LiveGraph x root base g tab) (logic : Logical x I K name)
    (now : LiveGraph X r base' g' t) (nlogic : BareLogical X J G y₀)
    (mo : o ∈ owners x) (mv : v ∈ owners X)
    (cut : spine x = us ++ (ms ++ vs)) (present : AtJoint X t v l r')
    (same : ∀ d, (o.src d).addr = (v.src d).addr)
    (hi : near d a b = some z) :
    Cross.target tab d z = some o.addr := by
  have w : near d l r' = some (site tags z) := by rw [outside.kept,hi];rfl
  have mem := present.mem w
  have old : z ∈ spine x := by
    rw [cut,←outside.cut]
    cases d
    · exact List.mem_append_right _ (List.mem_of_mem_head? hi)
    exact List.mem_append_left _ (List.mem_of_getLast? hi)
  exact relay live logic now nlogic mo mv old mem (same _) ((present.hit _ _ mem).mpr w)

end OwnerPatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
