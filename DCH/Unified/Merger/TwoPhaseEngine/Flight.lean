module
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedLaunch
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

variable {vs : List TaggedPoint} {stop : Word}

/-- The only heap accesses used in locating the final sample are
the links of the physical path. They are unchanged by arming a shot. -/
theorem last_same (path : DisjointCoreTwoPhase.Path f back stop cur vs)
    (sub : Seed.Contains f h) (d : Line) (prev : Word) :
    lastAt h back (rayLine d) vs cur prev = lastAt f back (rayLine d) vs cur prev := by
  induction path generalizing prev with
  | done => rfl
  | step _ lk _ _ _ ih =>
    simp only [lastAt,field,lk,sub _ _ lk,Option.map_some,Option.getD_some]
    split
    · exact ih _
    rfl

def Landing (x : Data) (sd : Bool) (τ : Params) (f : Heap) (c : PointCertificate S T G)
    (j : ColumnRay.Shot) (back : Bool) (cur : Word) (vs : List TaggedPoint)
    (a : Loc) (b : Option Loc) (rt : Option ℕ) :=
  Impact f back (lastAt f back (rayLine j.line) vs cur .nil)
    (exit (rayLine j.line) vs .nil) a b rt ∧
    (∀ y ∈ b, ColumnRay.Oriented x sd a y) ∧
    (Scan.Bracket τ back j.line a b c ∨ Scan.Contact τ (if back then c.left else c.right) a b j.line)

theorem firePinned_runs (p : Setup x sd τ f c j back)
    (pr : Present s.heap j back) (inc : Seed.Contains f s.heap) (aim : Exact.Target s j back cur)
    (path : DisjointCoreTwoPhase.Path f back j.stop cur vs)
    {a : Loc} {b : Option Loc} {rt : Option ℕ}
    (land : Landing x sd τ f c j back cur vs a b rt) :
    ∃ t k, (Exact.fireAt back).Runs s t k s.size ∧ saved t = saved s ∧
      Changes (j.cells back) s.heap t.heap ∧ ColumnRay.Done x sd τ c j back t.heap ∧
      t.heap.lookup j.line.addr = some (lineRow (record j.line a b rt)) ∧
      field t.heap j.site.addr (outer (!back)) = (if back then j.l else j.r) ∧
      k ≤ C_slice * (Direct.swept (rayLine j.line) vs).length + 91 := by
  obtain ⟨u,one,su,ptr,hu,filled⟩ := launchPinned_runs p pr inc aim
  have site : j.site.addr ∈ j.cells back := by simp [Shot.cells]
  have bd : (boundary j.site back).addr ∈ j.cells back := by simp [Shot.cells,Shot.bound]
  have ln : j.line.addr ∈ j.cells back := by simp [Shot.cells]
  have change₀ : Changes (j.cells back) s.heap u.heap := by
    rw [hu];exact .write (.write .refl ln (pr.mem _ ln) _) site (pr.mem _ site) _
  have sub := change₀.contains inc p.off
  obtain ⟨ready,rd⟩ := p.ready filled hu sub (Finmap.lookup_insert _) path
  obtain ⟨hit,orient,br⟩ := land
  have start : (if back then j.startR back cur else j.startL back cur) = cur := by cases back <;> rfl
  have input : PinnedInput u.heap j.site back j.line a b rt j.p j.q (j.startL back cur)
      (j.startR back cur) j.work j.stop vs :=
    ⟨ready,p.line,rd,p.head,p.other,f,sub,p.off _ site,p.off _ bd,by
      rw [start,last_same path sub];exact hit⟩
  obtain ⟨t,k,go,keep,heap,header,bound,written,cert,len,cost⟩ := pinnedRay_runs ptr input
  have geom : Scan.Geometry τ j.site back j.line a b c :=
    br.elim (fun valid => valid.geometry p.edge p.origin p.vertex)
      (fun contact => ⟨p.edge,p.vertex,p.origin,contact⟩)
  have y : (finished j.site back j.line a b rt).addr = j.site.addr := by cases back <;> rfl
  have e : boundary (finished j.site back j.line a b rt) back =
      installHit (j.bound back) j.line a b rt := by cases back <;> rfl
  rw [y] at header
  rw [e] at bound
  refine ⟨_,_,(Routine.seq_runs (port 27) one go).mono le_rfl (max_le le_rfl one.output_size),
    keep.trans su,?_,⟨a,b,rt,_,_,header,?_,written,cert geom,?_⟩,written,?_,?_⟩
  · rw [heap]
    exact ((change₀.write bd (pr.mem _ bd) _).write site (pr.mem _ site) _).write ln (pr.mem _ ln) _
  · rw [e];exact bound
  · rw [e];simpa [installHit,record] using orient
  · rw [field,header];cases back <;> rfl
  have eq := congrArg List.length (Direct.split_tests (rayLine j.line) vs)
  rw [List.length_append] at eq
  have same : siteReserve (finished j.site back j.line a b rt) = siteReserve j.site := by
    cases back <;> rfl
  have before := sliceLen_eq ready.site ready.bound (path_mono (start.symm ▸ path) sub)
  rw [same,before,len,Nat.add_sub_cancel,←eq,Nat.mul_add] at cost
  omega

end Wing
end DCH.Unified.Merger.TwoPhaseEngine
