module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OuterTransfer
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

structure Holds (x X : Data) (tab t : IncidentTable) (tags : Links)
    (us ms vs : List SiteData) (v : OwnerRec) (l r' : List SiteData) : Prop where
  cut : spine x = us ++ (ms ++ vs)
  present : AtJoint X t v l r'
  outside : ∃ a b, Beside (site tags) us ms vs l r' a b
  active : spine X ≠ []
  match_ : ∀ o ∈ owners x, (∀ d, (o.src d).addr = (v.src d).addr) →
    ∀ d z, z ∈ spine x → site tags z ∈ spine X →
      Cross.target t d (site tags z) = some v.addr → Cross.target tab d z = some o.addr

theorem Holds.word (passes : Holds x X tab t tags us ms vs v l r')
    (live : LiveGraph x root base g tab) (mo : o ∈ owners x)
    (same : ∀ d, (o.src d).addr = (v.src d).addr)
    (links : Linked x tab h o) :
    ∃ row, h.lookup o.addr = some row ∧
      ∀ high, row (field high) = pick t high v.addr .nil (spine X) := by
  obtain ⟨a,b,outer⟩ := passes.outside
  obtain ⟨p,q,j,row,rd,words⟩ := links
  have visit := passes.present
  obtain ⟨d,u,mu,hit⟩ := visit.covers passes.active
  rw [visit.hit _ _ mu,outer.kept] at hit
  obtain ⟨z,e,rfl⟩ := Option.map_eq_some_iff.mp hit
  have old := passes.cut.trans outer.cut.symm
  have mz : z ∈ spine x := by
    rw [old]
    cases d
    · exact List.mem_append_right _ (List.mem_of_mem_head? e)
    exact List.mem_append_left _ (List.mem_of_getLast? e)
  have eq := passes.match_ o mo same d z mz mu
    ((visit.hit _ _ mu).mpr (by rw [outer.kept,e]; rfl))
  have nd : (a ++ b).Nodup := by
    rw [←old]
    exact (SpineBack.unique live).of_map _
  obtain ⟨rfl,rfl⟩ := same_cut nd (old.symm.trans j.seq) e ((j.hit _ _ mz).mp eq)
  refine ⟨_,rd,?_⟩
  intro high
  rw [words,visit.pick_eq,outer.kept,Option.map_map]
  rfl

theorem holds (live : LiveGraph x root base g tab) (logic : Logical x I K name)
    (now : LiveGraph X r base' g' t) (nlogic : BareLogical X J G y₀)
    (mv : v ∈ owners X) (cut : spine x = us ++ (ms ++ vs))
    {news : List SiteData} (seq : spine X = us.map (site tags) ++ (news ++ vs.map (site tags)))
    (model : Model τ A J X c)
    (quiet : ∀ d, ∀ z ∈ band (us.map (site tags)) news (vs.map (site tags)),
      Cross.target t d z ≠ some v.addr) :
    ∃ l r', Holds x X tab t tags us ms vs v l r' := by
  obtain ⟨l,r',j⟩ := joint now nlogic model mv
  have ne := model.shape.nonempty
  refine ⟨l,r',cut,j,beside (j.seq.symm.trans seq) (j.seq ▸ ne) ?_,ne,?_⟩
  · intro d z m mem
    exact quiet _ _ mem ((j.hit _ _ (j.mem m)).mpr m)
  exact fun o mo e d _ old new => relay live logic now nlogic mo mv old new (e _)

end OwnerPatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
