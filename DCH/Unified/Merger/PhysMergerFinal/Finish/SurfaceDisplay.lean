module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceInput
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookMarks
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

set_option maxRecDepth 16384
namespace Block
open DisjointCoreCreate Relabel
open ArchiveNames
open Assemble
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {c : Records q} {x : Data} {w : SpineBack.Window}
  {ids : List ℕ} {g t : Heap} {pre post : Bool → List SiteData} {rim : List Loc}

structure Display (x : Data) (J : Inputs) (G : Finset Point) : Prop where
  partners : ∀ z ∈ x.both, ∀ o ∈ z.owner, DisjointCoreCreate.Bridge.OwnerAt x z o
  polarity : ∀ d, ∀ z ∈ x.archive d, z.polarity = d
  edges : (DisjointCoreCreate.Archive.ownerPairs x).Perm (mixed x.hull)
  ordinary : ArchiveNames.Ordinary x
  crossings : ArchiveNames.Crossings x
  tiles : ∀ᶠ t in levels, ArchiveBound.Tilings x (painted t J G) t
  guard : Guarded x J G

theorem Display.names {tags : Links} (view : Display x J G)
    (job : Work root I J K G u b flip p xs h f src out)
    (legal : J.Legal)
    (shape : ∀ d, x.lane d = (job.data.lane d).map (loc tags))
    (d : Bool) (z : SiteData) (mz : z ∈ x.archive d) (no : z.owner = none) :
    Indexing.Names x d z := by
  obtain ⟨t,rows,pad,model⟩ := (view.tiles.and
    ((TieBookWrapper.padded legal G).and job.post.model.exact)).exists
  apply ordinary_names view.ordinary pad.legal _ rows mz no
  intro i
  rw [shape,List.map_map]
  exact (model i).2.1

theorem Assemble.predictAt {r : Frame (3+N)}
    {q : Routed r y events div initial final s a elapsed work}
    {ctx : Context q} {c : Records q ctx}
    (built : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : ∀ d, SpineFront.HistoricalTips job.x I K d) (tags : TaggedCuts job.x)
    (image : Indexing.PlainImage ctx.archive (sta q) ctx.rows)
    (alloc : Alloc q c t ids)
    (show_ : Display (result q c ids g pre post rim) J G)
    (sub : (result q c ids g pre post rim).hull ⊆ (result q c ids g pre post rim).all)
    (visible : ∀ᶠ t in levels, rim.map (Loc.eval t) = (painted t J G).visible) :
    let a := result q c ids g pre post rim
    Body.Geometry job a (relabel q) ctx.bg ∧ Predict q c ids a (relabel q) ∧ Boundaries a := by
  intro a
  have map : ∀ d, a.lane d = (job.data.lane d).map (loc (relabel q)) := fun _ => rfl
  have names := show_.names job edit.pivot.2.2.2 map
  have geometry : Body.Geometry job a (relabel q) ctx.bg := by
    refine ⟨visible,show_.partners,show_.polarity,show_.edges,?_,show_.tiles,
      Assemble.geometry q c ids g pre post rim old edit tags,
      Assemble.marks q c ids g pre post rim old edit,show_.guard⟩
    intro d z mz no
    have own : (Incident.site (relabel q) z).owner = none := by simp [Incident.site,no]
    exact (names d _ (List.mem_append_right _ (List.mem_map_of_mem mz)) own).span own
  have simple := unique q c ids g pre post rim built edit (old b) image alloc
  obtain ⟨all,bounds,targets⟩ := all_bounds show_.ordinary show_.crossings
  refine ⟨geometry,forecast q c ids edit (proj q c ids g pre post rim (old b))
    (List.nodup_cons.mp simple).2 (archive_eq q c ids g pre post rim)
    (retained_cuts q c ids g pre post rim) geometry Outlook.clean sub map ?_ all targets (Assemble.owned q c ids alloc),bounds⟩
  intro d z mz
  have own : (Incident.site (relabel q) z).owner = none := by
    simp [Incident.site,fresh_freeAt q ctx d z mz]
  have mem : Incident.site (relabel q) z ∈ a.archive d :=
    List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ mz))
  exact (names d _ mem own).span own

theorem Surface.predict (s : Surface D k q c) (alloc : Alloc q c t ids)
    (show_ : Display (result q c ids g pre post rim) J G)
    (sub : (result q c ids g pre post rim).hull ⊆ (result q c ids g pre post rim).all)
    (visible : ∀ᶠ t in levels, rim.map (Loc.eval t) = (painted t J G).visible) :
    let a := result q c ids g pre post rim
    Body.Geometry job a (relabel q) ∧ Predict q c ids a (relabel q) ∧ Boundaries a := Assemble.predictAt s.built s.edit s.old s.tags
    (Indexing.plain_image s.edit s.search q.geo q.pass q.parts) alloc show_ sub visible

theorem Surface.predictable (s : Surface D k q c)
    (views : ∀ (t : Heap) ids, Alloc q c t ids → ∀ (rim : List Loc) u',
      IndexedHull.Names (result q c ids t pre post rim) J G u' →
      IndexedHull.Updated job.x (result q c ids t pre post rim) c.win D I J K G p u u' →
      (∀ᶠ σ in levels, rim.map (Loc.eval σ) = (painted σ J G).visible) →
      Display (result q c ids t pre post rim) J G) :
    Predictable q c := by
  intro t ids alloc
  obtain ⟨rim,u',names,rim_,visible⟩ := hull q c ids t pre post s.edit D
  have view := views t ids alloc rim u' names rim_ visible
  exact ⟨_,_,(s.predict alloc view rim_.1 visible).2.1⟩

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
