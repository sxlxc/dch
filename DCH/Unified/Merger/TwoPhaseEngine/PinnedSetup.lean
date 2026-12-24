module
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedRay
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

open ColumnRay CertRefine SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan
namespace Wing

open FingerTree24Mut
variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f h g : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {cur : Word} {s : State}
structure Setup (x : Data) (sd : Bool) (τ : Params) (f : Heap) (c : PointCertificate S T G)
    (j : ColumnRay.Shot) (back : Bool) : Prop where
  opposite : sd = !j.site.polarity
  apart : j.site.addr ≠ (j.bound back).addr
  head : j.site.addr ≠ j.line.addr
  other : (j.bound back).addr ≠ j.line.addr
  off : ∀ i ∈ j.cells back, i ∉ f
  pending : (j.bound back).kind = .awaiting
  line : (j.bound back).line = some j.line
  pivot : (j.bound back).vertex = endpoint back j.line.a j.line.b
  neighbor : ∃ u v, f.lookup (j.bound back).vertex.addr = some u ∧
    u (if back then 1 else 3) = .ptr (endpoint (!back) j.line.a j.line.b).addr ∧
    f.lookup (endpoint (!back) j.line.a j.line.b).addr = some v ∧
    v 2 = .ptr (endpoint (!back) j.line.a j.line.b).cache
  ca : TaggedPointRow f j.line.a.cache j.line.a.point
  cb : TaggedPointRow f j.line.b.cache j.line.b.point
  edge : Adjacent (upperVertices S) (j.line.a.eval τ) (j.line.b.eval τ)
  origin : (endpoint back j.line.a j.line.b).eval τ = c.origin
  vertex : (j.bound back).vertex.eval τ = c.origin

theorem Setup.ready {vs : List TaggedPoint} (p : Setup x sd τ f c j back) (pr : Present h j back)
    (heap : g = j.armed back cur h) (inc : Seed.Contains f g)
    (rd : h.lookup j.line.addr = some (lineRow j.line))
    (path : DisjointCoreTwoPhase.Path f back j.stop cur vs) :
    Scan.Ready g j.site back (rayLine j.line) j.p j.q (j.startL back cur) (j.startR back cur)
      j.work j.stop vs ∧ g.lookup j.line.addr = some (lineRow j.line) := by
  have rd : g.lookup j.line.addr = some (lineRow j.line) := by
    rw [heap,Shot.armed,Finmap.lookup_insert_of_ne _ p.head.symm,rd]
  have start : (if back then j.startR back cur else j.startL back cur) = cur := by cases back <;> rfl
  obtain ⟨_,la,ca⟩ := p.ca
  obtain ⟨_,lb,cb⟩ := p.cb
  refine ⟨⟨?_,?_,p.apart,p.pending,?_,f,inc,p.off _ (by simp [Shot.cells]),
    p.off _ (by simp [Shot.cells,Shot.bound]),?_,by rw [start];exact path⟩,rd⟩
  · rw [heap];exact Finmap.lookup_insert _
  · rw [heap];exact (Finmap.lookup_insert_of_ne _ p.apart.symm).trans pr.bound
  · change MergerReplace.Probe.Line g (Shadow.lineWord (j.bound back).line) _
    rw [p.line]
    exact ⟨j.line.addr,.nil,.nil,rfl,_,_,_,rd,rfl,rfl,rfl,rfl,⟨_,inc _ _ la,ca⟩,_,inc _ _ lb,cb⟩
  intro d m
  change d ∈ (j.bound back).line at m
  rw [p.line] at m
  obtain rfl := Option.mem_some_iff.mp m
  exact p.off _ (by simp [Shot.cells])


end Wing
end DCH.Unified.Merger.TwoPhaseEngine
