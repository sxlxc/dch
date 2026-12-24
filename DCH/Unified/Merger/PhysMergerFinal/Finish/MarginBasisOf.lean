module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginScope
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SiteClear
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexBody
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
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open Start Retiring DisjointCoreWindow.TaggedLane Indexing
open ArchivePath
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory}
  {job : Work root I J K G u b flip p xs h f src out}

namespace Margin.Scope
variable (a : Scope job) {i : ℕ} {z : SiteData} {d : Bool}

theorem site_iff :
    z ∈ a.data.archive d ↔ z ∈ job.data.archive d ∧ z.addr ∉ a.gone.map SiteData.addr := by
  simp [data,drop]

theorem restore_keys (m : i ∈ job.data.both.flatMap SiteData.ids) (live : i ∈ a.ext) :
    i ∈ a.data.both.flatMap SiteData.ids := by
  obtain ⟨v,mem,mv⟩ := List.mem_flatMap.mp m
  have hit : v.addr ∉ a.gone.map SiteData.addr := by
    intro bad
    obtain ⟨w,mw,eq⟩ := List.mem_map.mp bad
    obtain ⟨_,_,_,_,graph,_⟩ := job.post.indices
    have sub := (sites_sub job).subset
    have same := GraphRows.site_eq (GraphRows.body_unique graph.graph) (sub (a.sub mw))
      (i:=v.addr) (eq ▸ (show w.addr ∈ w.ids from List.mem_cons_self)) (sub mem) List.mem_cons_self
    subst w
    exact ((a.domain i).mp live).2 (List.mem_flatMap.mpr ⟨v,mw,mv⟩)
  refine List.mem_flatMap.mpr ⟨v,?_,mv⟩
  exact List.mem_append.mpr ((List.mem_append.mp mem).imp
    (fun m => a.site_iff.mpr ⟨m,hit⟩) (fun m => a.site_iff.mpr ⟨m,hit⟩))

theorem keep_site (m : z ∈ a.data.archive d) (n : i ∈ z.ids) (live : i ∈ job.ext) : i ∈ a.ext := by
  obtain ⟨mz,off⟩ := a.site_iff.mp m
  refine (a.domain i).mpr ⟨live,?_⟩
  intro bad
  obtain ⟨w,mw,m'⟩ := List.mem_flatMap.mp bad
  obtain ⟨_,_,_,_,graph,_⟩ := job.post.indices
  have sub := (sites_sub job).subset
  obtain rfl := GraphRows.site_eq (GraphRows.body_unique graph.graph)
    (sub (a.sub mw)) m' (sub (DisjointCoreCreate.Log.both mz)) n
  exact off (List.mem_map_of_mem mw)

theorem table (job : Work root I J K G u b flip p xs h f src out) :
    ∃ tab, Located job tab := by
  have read (v) (m : v ∈ job.data.all) :
      ∃ idx, ViewIndex job.ext v idx (MaskedAt job.x h v) := by
    obtain ⟨d,md⟩ := Ticket.locate m
    exact (job.post.live d v md).2
  let tab : IncidentTable := fun v => if h : v ∈ job.data.all then
      (read v h).choose else .blank 0
  exact ⟨tab, fun v mv => ⟨_,(read v mv).choose_spec,by simp [tab,mv]⟩⟩

def basis (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) (previous : Heap) :
    Basis job where
  ext := a.ext
  stock := a.data.archive
  prior := some previous
  sub := fun i m => Finmap.mem_keys.mpr (((a.domain i).mp (Finmap.mem_keys.mp m)).1)
  keep _ := List.filter_sublist
  heads := a.cut.heads
  root_row _ rd := by
    obtain ⟨q,lk,eq⟩ := a.cut.rootRow
    rw [untouched a.sub a.retired _ (.inl rfl)] at lk
    cases Option.some.inj (lk.symm.trans rd)
    exact ⟨_,eq,fun j lo hi => by simp [writeHeads,lo,hi]⟩
  cut _ _ m _ n := a.read
    (fun e => Legacy.no_cut (.inl e) m n)
    (fun hit => Legacy.no_cut (.inr (((sites_sub job).flatMap _).subset hit)) m n)
  nodes v mv := by
    obtain ⟨tab,loc⟩ := table job
    apply a.read
    · exact (Legacy.index (.inl rfl) actual edit loc mv).2.2.1
    intro n
    exact (Legacy.index (.inr (((sites_sub job).flatMap _).subset n)) actual edit loc mv).2.2.1 rfl
  index v mv u read := by
    obtain ⟨tab,loc⟩ := table job
    obtain ⟨_,lk,ptr,_⟩ := read.loc
    have eq := (ptr_of_located loc mv).eq (show Ptr job.ext v u.addr from ⟨_,lk,ptr⟩)
    rw [←eq]
    apply a.read
    · exact (Legacy.index (.inl rfl) actual edit loc mv).2.2.2
    intro n
    exact (Legacy.index (.inr (((sites_sub job).flatMap _).subset n)) actual edit loc mv).2.2.2 rfl
  limbs_in d built ed := by
    obtain ⟨tab,loc⟩ := table job
    intro i m
    refine Finmap.mem_keys.mpr ((a.domain i).mpr
      ⟨Finmap.mem_keys.mp ((view_ext built ed d).live m),?_⟩)
    intro bad
    obtain ⟨z,mz,n⟩ := List.mem_flatMap.mp bad
    have hit := ((sites_sub job).flatMap SiteData.ids).subset
      (List.mem_flatMap.mpr ⟨z,a.sub mz,n⟩)
    obtain ⟨_,_,_,_,graph,_⟩ := job.post.indices
    have off : i ≠ root := fun e => (List.nodup_cons.mp graph.graph.unique).1
      (List.mem_append_right _ (e ▸ hit))
    exact Legacy.limb (.inr hit) built ed loc off d m
  site _ _ m _ n := a.keep_site m n
  away _ := a.read

end Margin.Scope

end DCH.Unified.Merger.PhysMergerFinal.Finish
