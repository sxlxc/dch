module
public import DCH.Unified.Merger.ColumnRay.Arm
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical
open DisjointCoreFront CertRefine PerturbCmp SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f h g : Rows} {sd back : Bool} {τ : Params} {j : Shot} {vs : List Loc}

structure Plan (x : Data) (sd : Bool) (τ : Params) (f : Rows) (c : PointCertificate S T G)
    (j : Shot) (back : Bool) (vs : List Loc) : Prop where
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
  ca : Shadow.Cache f j.line.a
  cb : Shadow.Cache f j.line.b
  wall : ∀ v ∈ x.lane sd, ∀ r, f.lookup v.addr = some r → r (link back) = j.stop → r 7 = .nil
  edge : Adjacent (upperVertices S) (j.line.a.eval τ) (j.line.b.eval τ)
  origin : (endpoint back j.line.a j.line.b).eval τ = c.origin
  vertex : (j.bound back).vertex.eval τ = c.origin
  aligned : Aligned τ f back j.line (Direct.samples x sd back vs) (x.lane sd) c
  roof : ∀ w ∈ vs, let y := Direct.sample x sd back w
         CorrectSign τ j.line y ∧ y.eval τ ∈ clippedRegion (upperClosure T) G ∧
         ahead back c.origin (w.eval τ) ∧ ahead back (w.eval τ) (y.eval τ)

def Done (x : Data) (sd : Bool) (τ : Params) (c : PointCertificate S T G)
    (j : Shot) (back : Bool) (h : Rows) :=
  ∃ a b rt l r, let y := finished j.site back j.line a b rt
    h.lookup j.site.addr = some (siteRow y j.p j.q l r j.work) ∧
    h.lookup (j.bound back).addr = some (boundRow (boundary y back) j.stop) ∧
    h.lookup j.line.addr = some (lineRow (record j.line a b rt)) ∧
    (boundary y back).matches τ back (.selected c) ∧
    ∀ d ∈ (boundary y back).line, ∀ u ∈ d.hitA, ∀ v ∈ d.hitB, Oriented x sd u v

theorem Done.keep {ids : List ℕ} (p : Done x sd τ c j back h) (chg : Changes ids h g)
    (away : (j.cells back).Disjoint ids) : Done x sd τ c j back g := by
  obtain ⟨a,b,rt,l,r,out⟩ := p
  refine ⟨a,b,rt,l,r,?_⟩
  rw [chg.read (away (by simp [Shot.cells] : j.site.addr ∈ j.cells back)),
    chg.read (away (by simp [Shot.cells] : (j.bound back).addr ∈ j.cells back)),
    chg.read (away (by simp [Shot.cells] : j.line.addr ∈ j.cells back))]
  exact out

variable {cur : Word}
theorem Plan.ready (p : Plan x sd τ f c j back vs) (pr : Present h j back)
    (heap : g = j.armed back cur h) (inc : Seed.Contains f g)
    (rd : h.lookup j.line.addr = some (lineRow j.line))
    (path : Path f back j.stop cur (Direct.samples x sd back vs)) :
    Ready g j.site back (rayLine j.line) j.p j.q (j.startL back cur) (j.startR back cur)
      j.work j.stop (Direct.samples x sd back vs) ∧ g.lookup j.line.addr = some (lineRow j.line) := by
  have rd : g.lookup j.line.addr = some (lineRow j.line) := by
    rw [heap,Shot.armed,Finmap.lookup_insert_of_ne _ p.head.symm,rd]
  have start : (if back then j.startR back cur else j.startL back cur) = cur := by cases back <;> rfl
  have ca := inc _ _ p.ca
  have cb := inc _ _ p.cb
  refine ⟨⟨?_,?_,p.apart,p.pending,?_,f,inc,p.off _ (by simp [Shot.cells]),
    p.off _ (by simp [Shot.cells,Shot.bound]),?_,by rw [start];exact path⟩,rd⟩
  · rw [heap];exact Finmap.lookup_insert _
  · rw [heap];exact (Finmap.lookup_insert_of_ne _ p.apart.symm).trans pr.bound
  · change MergerReplace.Probe.Line g (Shadow.lineWord (j.bound back).line) _
    rw [p.line]
    exact ⟨j.line.addr,.nil,.nil,rfl,_,_,_,rd,rfl,rfl,rfl,rfl,⟨_,ca,rfl,rfl,rfl⟩,_,cb,rfl,rfl,rfl⟩
  intro d m
  change d ∈ (j.bound back).line at m
  rw [p.line] at m
  obtain rfl := Option.mem_some_iff.mp m
  exact p.off _ (by simp [Shot.cells])

end DCH.Unified.Merger.ColumnRay
