module
public import DCH.Unified.Merger.TwoPhaseEngine.WalkCredit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay Fusion CertRefine Overlay
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {x : Data} {sd : Bool}
  {τ : Params} {base f : Heap} {m limit : ℕ}

/-- The local ray obligation concerns a single actual split. It contains
no assumptions about the subsequent queue, its footprint or its fuel. -/
def Routes (x : Data) (sd : Bool) (τ : Params) (f : Heap)
    (S T : Finset Point) (H : Finset Shortcut) :=
  ∀ {s t : State} {j : Job S T H} {w g n i l r} {c : PointCertificate S T H}
    {q : PayloadQuery j.state j.a j.d} {win p d},
    Pending x sd τ j → Source x sd τ s j w g n → Fork s t j w g n i l r →
    ∀ free : q.colors.Uncolored (i+1), Fits j c i free.real.2 →
    RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1 →
    Above (discretize T H) j → Second.Cursors x sd τ s j →
    Seed.Contains f (g.erase j.z.addr) →
    Launch x (!sd) τ (g.erase j.z.addr) t.heap c l r win p d →
    ∃ ls rs lo hi,
      Wing.Route x (!sd) τ (g.erase j.z.addr) c (Wing.full l) true p win.left ls lo ∧
      Wing.Route x (!sd) τ (g.erase j.z.addr) c (Wing.full r) false d win.right rs hi ∧
      Wing.WallOn x (!sd) lo ∧ Wing.WallOn x (!sd) hi

theorem Funded.maintains (inc : Seed.Contains f base) (cap : peak base m ≤ limit)
    (lane : LaneAccess x sd f τ S) (outer : LaneAccess x (!sd) f τ T)
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (pins : ∀ h, Seed.Contains f h → ∀ b, PinnedLane x h b)
    (paths : ∀ h, Seed.Contains f h → ∃ loc : Point → Loc,
      (∀ v ∈ x.lane (!sd), loc (v.eval τ) = v) ∧
      (∀ z ∈ ClippedChain T H, loc z ∈ x.lane (!sd)) ∧ Wing.Path true T H τ h loc)
    (signs : ∀ a ∈ x.lane sd, ∀ z ∈ x.lane (!sd), Exact.XSign true (Exact.point a) τ z)
    (routes : Routes x sd τ f S T H) :
    Maintains x sd τ base limit (Funded (S:=S) (T:=T) (H:=H) x sd τ f base m) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro s js done fuel ⟨_,live,_⟩
    exact ⟨live.layout.1,live.layout.2.trans cap⟩
  · rintro s j js done fuel ⟨_,live,_⟩
    obtain ⟨le,rest⟩ := live.ready inc lane
    exact ⟨le.trans cap,rest⟩
  · intro s j js done fuel w g n t k y q stop pre _ go park
    exact pre.pause go park
  rintro s j js done fuel w g n t k i l r c q ⟨cost,live,cur,credit⟩ src run fork free fit
  have sub : Seed.Contains f (g.erase j.z.addr) := fun _ _ rd =>
    fork.interior live.layout.1 _ _ (inc _ _ rd)
  obtain ⟨loc,inv,mem,path⟩ := paths _ sub
  obtain ⟨_,_,mem',path'⟩ := paths f (fun _ _ rd => rd)
  obtain ⟨v,p,d,launch⟩ := live.launch inc lane outer path' mem' fork free fit
  obtain ⟨roof,above⟩ := live.1.2.2.1 _ List.mem_cons_self
  have cursor := cur _ List.mem_cons_self
  obtain ⟨ls,rs,lo,hi,left,right,wl,wr⟩ := routes
    (live.1.2.2.2.1 _ List.mem_cons_self) src fork free fit roof above cursor sub launch
  obtain ⟨a,ma,_,_,ptr,_,va,_,lt,_,tight⟩ := cursor.fork src fork
  have pair := launch.pair _ _ _ _ left right
  have sg := fork.signs src free (live.1.2.2.2.1 _ List.mem_cons_self).lane.subset
    (pins _ sub _) launch.west signs
  have cover : ∀ z ∈ v.all, z.eval τ ∈ UpperChain T := by
    intro z mz
    rw [←outer.chain.order]
    exact List.mem_map_of_mem (launch.slice mz)
  have aim := Aim.of_pinned fit roof (pins _ sub _) path inv mem sg ma ptr va
    (lt.trans fit.2.1.1).le cover
    ⟨launch.slice (by simp [Window.all,ColumnRay.Window.left]),
      launch.slice (by simp [Window.all,ColumnRay.Window.right])⟩ launch.edge launch.bracket pair
  have charge := fit.columns j.z j.z (UpperChain T)
  have room := live.1.2.2.2.2
  simp only [List.map_cons,List.sum_cons] at room
  have le : openColumns (UpperChain T) c.left.1 c.right.1 ≤ cost := by omega
  refine ⟨_,(fit.credit (a.eval τ) j.z j.z tight credit le).1,lo,hi,aim,?_⟩
  intro out b e reg fire land guards lineL lineR
  obtain ⟨y,west,my,ry,ly,wy⟩ := left.written launch.west land.2.2.1 lineL wl outer.pin
  obtain ⟨z,east,mz,rz,lz,wz⟩ := right.written launch.east land.2.2.2 lineR wr outer.pin
  refine ⟨y,z,west,east,my,mz,ry,rz,?_⟩
  intro u swap head bank _ _
  obtain ⟨_,next,more⟩ := live.children cur inc lane outer gp dis src run fork free fit reg
    fire land west east my mz guards ly lz wy wz swap head bank
  exact ⟨_,next,more,(fit.credit (a.eval τ) y z tight credit le).2⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
