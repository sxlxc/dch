module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseOverlay
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseExecute
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseActual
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

structure Ready (J : Inputs) (K : Finset Point) (name : Name) (root : ℕ) (x : Data) (h : Heap) :
    Prop extends Supplied J K name root x h where
  free : x.Unanchored
  empty : ∀ d i dir, x.jump d i dir = none
  bounds : Boundaries x

theorem Ready.make (live : LiveGraph x root base placedHeap tab) (ov : SpineOverlay x placedHeap h)
    (top : h.lookup root = some (headerRow x))
    (logic : BareLogical x J K name)
    (geo : ∀ᶠ τ in levels, Geometry τ (painted τ J K) x h (Axis.columns τ (painted τ J K) x))
    (tags : TaggedCuts x) (tips : ∀ b, SpineFront.HistoricalTips x J K b)
    (free : x.Unanchored) (empty : ∀ d i dir, x.jump d i dir = none) (clean : Boundaries x) :
    Ready J K name root x h := by
  obtain ⟨ord,cross⟩ := names_of_graph live.graph logic clean
  exact ⟨⟨⟨_,_,_,live,ov⟩,top,logic,geo,ord,cross,tags,tips⟩,free,empty,clean⟩

theorem Ready.step (r : Ready J K name root x h)
    (span : x.lane job.lane = pre ++ us ++ tail)
    (eligible : Covered (fun τ => painted τ J K) x job us)
    (p : Processed x (rinse h us) root job.lane us dst g t gone) (safe : SafeLines x gone)
    (geo : ∀ᶠ τ in levels, ∀ d, Tracked dst (painted τ J K) τ d ∧
      History.Paired τ (painted τ J K) dst d) :
    Ready J K name root dst (repinned job us g) := by
  obtain ⟨base,place,tab,live,ov⟩ := r.graph
  obtain ⟨a,kept⟩ := p.kept
  have sub : us ⊆ x.lane job.lane := by intro v mv;simp [span,mv]
  have marks := (p.inherited span).marks a p.state r.logic (geo.mono fun _ ok d => (ok d).1)
  have logic := a.logical kept safe p.state marks r.free r.empty r.logic geo
  have next := p.graph (job:=job) a kept safe live ov sub r.free r.logic.index r.top
  have geom := p.newGeometry a r.toSupplied live.graph next.graph logic span eligible
  have overlay := p.overlay a r.toSupplied live ov sub logic geom
  have orig := p.origins span r.tags r.tips (fun d _ m =>
    source_side (by rw [←r.logic.sources d];exact m))
  exact Ready.make next overlay (p.newHeader a (raw_of_graph live ov r.top) sub) logic geom
    orig.1 orig.2 (a.free r.free) (by rw [a.jump];exact r.empty) (a.bounds r.bounds)

theorem preserved (J : Inputs) (K : Finset Point) (name : Name) (root : ℕ) :
    Preserved (fun τ => painted τ J K) root (Ready J K name root) := by
  constructor
  · intro x h r
    obtain ⟨_,_,_,_,ov⟩ := r.graph
    exact ⟨r.ordinary,r.crossings,⟨_,_,ov⟩,r.geo.mono fun _ g => ⟨g.order,g.bounds⟩⟩
  intro x h g t gone dst j pre vs tail r span _ eligible p safe geo
  exact r.step span eligible p safe geo

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
