module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Marked.Loop
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Access
import Mathlib.Tactic

/-! Set up the reverse sweep with physical cursors on the surviving representatives. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Marked
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine ArchiveWindow
open DCH.Unified.JoinDelete Cleanup

open Launch (oldInner edited family)
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h₀ f₀ : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h₀ f₀ src out} {τ : Params}
  {tab : CandidateTable (edited w τ)} {h g f base : Heap} {v m : Word} {es : List Entry}


open Second Refine MergerCharges

structure Access (w : Work root I J K G u b flip p xs h₀ f₀ src out) (τ : Params) : Prop where
  context : Reverse.Context w τ
  ready : ∀ d, LaneAccess w.data d w.ext τ ((painted τ J G).side d).toFinset
  signs : ∀ a ∈ w.data.lane b, ∀ z ∈ w.data.lane (!b), Exact.XSign true (Exact.point a) τ z
  surface : Ribbon.Surface w.data (!b) w.ext τ (oldInner w τ) (RevFamily w τ)
  tests : Wing.ClippedSigns w.ext w.data (!b) τ

theorem access (legal : J.Legal) :
    ∀ᶠ τ in levels, Access w τ := by
  obtain ⟨_,_,post⟩ := w.post.slab
  filter_upwards [context w legal,front_access w.post legal,
    Wing.pivot_signs (w.data.lane b) (w.data.lane (!b)),post.logical.geometry,
    w.post.model.exact,Contact.guards w.post.pins (!b),Wing.clipped_signs w.ext w.data (!b)]
    with τ ctx lane signs past now guards sg
  refine ⟨ctx,lane,signs,⟨lane _,(now (!b)).2.2,(now (!b)).1.region,?_,
    guards,w.post.pins,(now (!b)).1.apart⟩,sg⟩
  obtain ⟨_,cert,_⟩ := past
  intro k mk
  obtain ⟨u,mu,_,l,r⟩ := w.post.model.cuts _ _ mk
  rw [l,r]
  exact (cert.directions (!b)).valid u (CutList.retained_mem.mp mu).1

variable {s t : State} {ys zs : List SiteData} {raw : List (BandAt w τ)}
  {blocks : List (Block w τ tab)} {frame aux o : Heap} {limit : ℕ}

theorem Access.engine (a : Access w τ)
    (safe : Index.Safe w.ext g) (inc : Seed.Contains g aux) (slots : ℕ)
    (cap : peak aux slots ≤ limit) :
    Marked.Engine w.data b τ (edited w τ) (oldInner w τ) (RevFamily w τ) g aux slots limit := by
  refine ⟨inc,cap,safe.lane (a.ready _),safe.lane (a.ready _),
    ⟨safe.lane a.surface.lane,a.surface.owners,a.surface.region,a.surface.valid,?_,
      safe.pins a.surface.pins,a.surface.apart⟩,
    ⟨fun d h => a.tests.orient d ⟨safe.symm.cache h.1,safe.symm.cache h.2⟩,
      fun d h => a.tests.side d ⟨safe.symm.cache h.1,safe.symm.cache h.2⟩,
      fun p h => a.tests.meetX p (safe.symm.cache h)⟩⟩
  intro k mk
  obtain ⟨l,r,br,scope,_,rd,left,right⟩ := a.surface.guards k mk
  obtain ⟨q,lq,eq,_⟩ := safe.read rd
  exact ⟨l,r,br,scope,q,lq,(eq 8 (by decide) (by decide)).trans left,
    (eq 9 (by decide) (by decide)).trans right⟩

theorem prepare_all (a : Access w τ) (inc : Seed.Contains w.ext frame)
    (rep : Repaired raw) (p : rep.Packet xs.length)
    (shape : Shape raw blocks) (built : Loaded w.data b τ base zs blocks s ys)
    (layout : Refine.Layout frame s (jobs blocks ys) [])
    (cap : peak frame (slotBound xs.length blocks.length) ≤ limit)
    (scratch : Scratch) :
    let js := jobs blocks ys
    ∃ t d g aux o, Marked.pass.Runs (packed s scratch) (packed t d)
      (9+Marked.bill js) (limit+Index.count js) ∧
      Prepared w.data b τ w.ext frame o s t js g aux ∧
      Marked.Engine w.data b τ (edited w τ) (oldInner w τ) (RevFamily w τ) g aux
        (slotBound xs.length blocks.length) (limit+Index.count js) ∧
      Marked.Good w.data b τ g aux (slotBound xs.length blocks.length)
        t js [] (bandVolume (UpperChain (roof w τ)) raw) := by
  intro js
  obtain ⟨sl⟩ := a.context.1
  have gp : GeneralPosition (edited w τ ∪ oldInner w τ : Finset Point) := by
    rw [Finset.union_comm];exact rep.geometry.gp
  have cuts := fun k m => (sl.fr.rev k m).shrink sl.fr.shrink Set.Subset.rfl
  have pos := shape.positive rep cuts built.models
  have width := shape.widths rep
  have chain := (a.ready b).chain.order
  have space := built.space chain rep p shape
  have old := space.size layout
  have lim : s.size ≤ limit := by unfold peak at cap;omega
  obtain ⟨loc,inv,mem,path⟩ := a.surface.road w.a.pivot
  have cur := started built a.surface gp rep.geometry.dis.symm
  obtain ⟨o,part,keys⟩ := layout.1
  have list := Index.projectedList layout part keys
  have sites := sites_ready built part keys (a.ready b) a.surface width inv pos cur
  have map : RouteMap w.data b τ (Ribbon.reps w.data (!b) τ) ∅ w.ext loc :=
    ⟨path true,inv,fun _ m _ h => a.signs _ m _ (mem _ h),(a.ready b).cache⟩
  obtain ⟨t,d,g,aux,go,ready,table⟩ := Marked.pass_runs a.surface map sites list part inc layout.2.2.2.2.1 scratch
  have peak' : peak aux (slotBound xs.length blocks.length) ≤ limit + Index.count js := by
    have card : aux.keys.card = frame.keys.card + Index.count js := ready.undo.size
    unfold peak at cap ⊢
    omega
  have eng := a.engine ready.safe ready.current _ peak'
  have layout' := ready.layoutAt layout keys list
  obtain ⟨more,siblings⟩ := ready_move ready part keys (fun _ m => (cur _ m).straddles) (built.resident eng.outer.pin eng.outer.chain width)
  refine ⟨t,d,g,aux,o,go.mono le_rfl (Nat.add_le_add_right lim _),ready,eng,
    ⟨⟨layout',?_,pos,built.pending chain width,shape.band_allowance built.models _⟩,space,siblings⟩,
    more,table⟩
  have := space.size layout'
  unfold peak
  omega


end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Marked
