module
public import DCH.Unified.Merger.TwoPhaseEngine.LaneWings
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {bottom : Word}
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

variable {q : PayloadQuery j.state j.a j.d} {v : ColumnRay.Window}
  {ext : Heap} {m fuel : ℕ} {L : List Point}

theorem Fork.interior (fork : Fork s t j w g n i l r)
    (layout : Layout base s (j::js) done bottom) :
    Seed.Contains base (g.erase j.z.addr) := by
  obtain ⟨⟨o,part,keys⟩,nd,_⟩ := layout
  obtain ⟨_,_,_,_,_,_,_,_,_,hdr,sp⟩ := fork
  have old := Region.of_split part keys nd
  simp only [footprint,List.map_cons,List.cons_append,List.flatMap_cons,List.flatMap_append] at old
  exact (old.parent hdr sp).1.keep

structure Launch (x : Data) (sd : Bool) (τ : Params) (f h : Heap) (c : PointCertificate S T H)
    (l r : ColumnRay.Shot) (v : ColumnRay.Window) (p d : Word) : Prop where
  wings : Wings (x.lane sd) v
  slice : v.all ⊆ x.lane sd
  edge : Adjacent (ClippedChain T H) (v.l.eval τ) (v.r.eval τ)
  bracket : Exact.Bracket τ v c.origin
  west : Wing.Setup x sd τ f c l true
  east : Wing.Setup x sd τ f c r false
  start : Wing.Starts h v.l v.r p d
  pair : ∀ ls rs lo hi, Wing.Route x sd τ f c (Wing.full l) true p v.left ls lo →
    Wing.Route x sd τ f c (Wing.full r) false d v.right rs hi →
      Wing.ThroughPair x sd τ f h c l r v ls rs lo hi

theorem LiveJobs.launch
    (live : LiveJobs x sd τ ext base m (discretize T H) L s (j::js) done fuel)
    (inc : Seed.Contains ext base) (lane : LaneAccess x sd ext τ S)
    (outer : LaneAccess x (!sd) ext τ T)
    (path : Wing.Path true T H τ ext loc)
    (mem : ∀ z ∈ ClippedChain T H, loc z ∈ x.lane (!sd))
    (fork : Fork s t j w g n i l r)
    (free : q.colors.Uncolored (i+1)) (fit : Fits j c i free.real.2) :
    ∃ v p d, Launch x (!sd) τ (g.erase j.z.addr) t.heap c l r v p d := by
  obtain ⟨⟨layout,_,positive,pending,_⟩,_⟩ := live
  have sep := fork.interior layout
  have keep : Seed.Contains ext (g.erase j.z.addr) := fun _ _ rd => sep _ _ (inc _ _ rd)
  obtain ⟨west,east⟩ := fork.setup (pending j List.mem_cons_self) lane keep free fit
  obtain ⟨_,slice,adj,pivot⟩ := clipped_window path mem fit (positive j List.mem_cons_self).1
  obtain ⟨v,wings,sub,edge,br⟩ := expand_wings outer slice adj pivot
  obtain ⟨_,_,_,branch,_⟩ := fork
  have through : Seed.Contains ext t.heap := fun _ _ rd => branch.sub _ _ (keep _ _ rd)
  obtain ⟨p,d,starts⟩ := start_words (t:=t) outer.pin through sub
  refine ⟨v,p,d,wings,sub,edge,br,west,east,starts,?_⟩
  intro ls rs lo hi first second
  have link (a : Loc) (m : a ∈ v.all) : Wing.Backlink t.heap a := by
    obtain ⟨_,rd,_,_,_,ptr⟩ := outer.cache _ (sub m)
    exact ⟨_,through _ _ rd,ptr⟩
  have stops : l.stop = l.l ∧ r.stop = r.r := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := branch.allocation
    exact ⟨rfl,rfl⟩
  exact ⟨branch.sub,br.sorted,west,east,branch.left,branch.right,branch.separate,
    link _ (by simp [Window.all,ColumnRay.Window.left]),
    link _ (by simp [Window.all,ColumnRay.Window.right]),stops.1,stops.2,p,d,starts,first,second⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
