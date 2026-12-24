module
public import DCH.Unified.Merger.ColumnRay.Prime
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
  {x : Data} {f : Rows} {sd back : Bool} {τ : Params} {j : Shot} {vs : List Loc}
  {s : StoreCol} {cur : Word}

def tests (x : Data) (sd back : Bool) (j : Shot) (vs : List Loc) :=
  (Direct.swept (rayLine j.line) (Direct.samples x sd back vs)).length

theorem fire_runs (live : Direct.Live x f sd) (inj : Set.InjOn Loc.addr {v | v ∈ x.lane sd})
    (p : Plan x sd τ f c j back vs) (pr : Present s.heap j back)
    (inc : Seed.Contains f s.heap) (aim : Aim s j back cur)
    (path : Path f back j.stop cur (Direct.samples x sd back vs)) (onLane : On (x.lane sd) cur) :
    ∃ t k, (fire back).Runs s t k s.size ∧ saved t = saved s ∧
      Changes (j.cells back) s.heap t.heap ∧ Done x sd τ c j back t.heap ∧
      k ≤ C_slice * tests x sd back j vs + 91 := by
  obtain ⟨u,one,su,ptr,hu,filled⟩ := launch_runs p pr inc aim
  have site : j.site.addr ∈ j.cells back := by simp [Shot.cells]
  have bd : (boundary j.site back).addr ∈ j.cells back := by simp [Shot.cells,Shot.bound]
  have ln : j.line.addr ∈ j.cells back := by simp [Shot.cells]
  have change₀ : Changes (j.cells back) s.heap u.heap := by
    rw [hu];exact .write (.write .refl ln (pr.mem _ ln) _) site (pr.mem _ site) _
  have sub := change₀.contains inc p.off
  obtain ⟨ready,rd⟩ := p.ready filled hu sub (Finmap.lookup_insert _) path
  obtain ⟨a,b,hit,orient,br⟩ := located live inj p.aligned path sub onLane p.wall
  have start : (if back then j.startR back cur else j.startL back cur) = cur := by cases back <;> rfl
  have input : RayInput u.heap j.site back j.line a b j.p j.q (j.startL back cur)
      (j.startR back cur) j.work j.stop (Direct.samples x sd back vs) :=
    ⟨ready,p.line,rd,p.head,p.other,f,sub,p.off _ site,p.off _ bd,by rw [start];exact hit⟩
  obtain ⟨rt,t,k,go,keep,_,heap,header,bound,written,cert,len,cost⟩ :=
    rayRoutine_runs ptr input
  have geom := Scan.Bracket.geometry (z:=j.site) br p.edge p.origin p.vertex
  have y : (finished j.site back j.line a b rt).addr = j.site.addr := by cases back <;> rfl
  have e : boundary (finished j.site back j.line a b rt) back =
      installHit (j.bound back) j.line a b rt := by cases back <;> rfl
  rw [y] at header
  rw [e] at bound
  refine ⟨_,_,(Routine.seq_runs (port 27) one go).mono le_rfl (max_le le_rfl one.output_size),
    keep.trans su,?_,⟨a,b,rt,_,_,header,?_,written,cert geom,?_⟩,?_⟩
  · rw [heap]
    exact ((change₀.write bd (pr.mem _ bd) _).write site (pr.mem _ site) _).write ln (pr.mem _ ln) _
  · rw [e];exact bound
  · rw [e]
    simpa [installHit,record] using orient
  have eq := congrArg List.length
    (Direct.split_tests (rayLine j.line) (Direct.samples x sd back vs))
  rw [List.length_append] at eq
  have same : siteReserve (finished j.site back j.line a b rt) = siteReserve j.site := by
    cases back <;> rfl
  have before := sliceLen_eq ready.site ready.bound (path_mono (start.symm ▸ path) sub)
  rw [same,before,len,Nat.add_sub_cancel,←eq,Nat.mul_add] at cost
  unfold tests
  omega

end DCH.Unified.Merger.ColumnRay
