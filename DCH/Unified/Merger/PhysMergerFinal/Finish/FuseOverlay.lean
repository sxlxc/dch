module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseOwnerLinks
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSuppliedState
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseResetPins
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchivePrevious
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMarks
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
namespace Fuse
open DisjointCoreCreate Chord
variable {x dst : Data} {root : ℕ} {h g base k : Heap}
  {u c : Cut} {d b : Bool} {l r : Loc} {pre vs tail us : List Loc}
  {cs gone : List Cut} {t : TieBookWrapper.Mem}


open TieBookWrapper (Row)
open AdjacentRun
variable {i : ℕ} {v : Loc} {extra : List ℕ} {row : Row}

open GraphRows
variable {tab : IncidentTable} {placedHeap : Heap} {job : Job} {j : Fin 10}

open SpineCore.Init Overlay Extract
variable {J A : Inputs} {K : Finset Point} {name : Name} {τ : Params}
  {C D : SpineCore.Columns}

theorem names_of_graph (graph : Graph x root base)
    (old : BareLogical x J K name) (clean : Boundaries x) :
    ArchiveNames.Ordinary x ∧ ArchiveNames.Crossings x := by
  refine ⟨fun _ _ m => ArchiveNames.old_bare graph old clean m,?_⟩
  intro d z mz nonempty
  obtain ⟨o,own⟩ := Option.ne_none_iff_exists'.mp nonempty
  obtain ⟨_,cert⟩ := old.cert.exists
  obtain ⟨_,_,_,_,_,_,_,lo,hi,_⟩ := (cert.directions d).crossings _ mz o own
  refine ⟨?_,fun e me => ⟨?_,clean _ z mz e me⟩⟩
  · obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mz
    obtain ⟨_,l,r,_,owner⟩ := (graph.resident d).rows i lt
    refine ⟨?_,fun _ m => (owner _ m).2⟩
    intro high line m
    have bound : ((x.archive d)[i].endAt high).stored x base := by
      cases high
      · exact l
      exact r
    obtain ⟨a,b,_,p,q⟩ := bound.2.2 _ m
    exact ⟨a,b,p,q⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at me
  rcases me with rfl|rfl
  · exact lo.1
  exact hi.1

theorem AdjacentRun.Processed.newGeometry
    (p : Processed x (rinse h us) root job.lane us dst g t gone) (a : Relabeled x dst)
    (sup : Supplied J K name root x h)
    (old : Graph x root base) (new_ : Graph dst root k)
    (logic : BareLogical dst J K name)
    (span : x.lane job.lane = pre ++ us ++ tail)
    (eligible : Covered (fun τ => painted τ J K) x job us) :
    ∀ᶠ τ in levels, Geometry τ (painted τ J K) dst (repinned job us g)
      (Axis.columns τ (painted τ J K) dst) := by
  have pins := p.pins sup.state old new_ sup.logic logic span eligible sup.geo
  have sub : us ⊆ x.lane job.lane := by intro v mv;simp [span,mv]
  have prev := eventually_all.mpr (History.from_bare sup.logic)
  have after_ := eventually_all.mpr (History.from_bare logic)
  filter_upwards [SpineBack.models_before sup.logic,SpineBack.models_before logic,
    pins,prev,after_,sup.geo] with τ m n pair done₀ done₁ geo
  exact ⟨n.shape.order,n.shape.bounds,pair.2,p.ownerLinks a old.unique sub geo.owners
    (a.columns m.shape n.shape done₀ done₁),pair.1⟩

theorem AdjacentRun.Processed.overlay
    (p : Processed x (rinse h us) root d us dst g t gone) (a : Relabeled x dst)
    (sup : Supplied J K name root x h)
    (live : LiveGraph x root base placedHeap tab) (ov : SpineOverlay x placedHeap h)
    (sub : us ⊆ x.lane d) (logic : BareLogical dst J K name)
    (geo : ∀ᶠ τ in levels, Geometry τ (painted τ J K) dst (repinned job us g)
      (Axis.columns τ (painted τ J K) dst)) :
    SpineOverlay dst (GraphRows.placed dst root (a.table tab) (repinned job us g))
      (repinned job us g) := by
  have raw := p.newRaw (job:=job) a live.graph (raw_of_graph live ov sup.top) sub
  have line := p.site_line (job:=job) a ov live.graph.unique sub
  have ends := p.ends (job:=job) a sub
  obtain ⟨_,m,facts⟩ := ((SpineBack.models_before logic).and geo).exists
  have cache := cache_headers p.state facts.assigned
  refine ⟨line_mask raw m.shape line ends facts.owners cache,m.shape.nonempty,m.shape.streams,
    SpineBack.ofLine line,ends,cache,?_⟩
  filter_upwards [logic.cert,geo] with τ cert model A c
  rw [Axis.same_input_before c.bare cert]
  exact ⟨_,model⟩

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
