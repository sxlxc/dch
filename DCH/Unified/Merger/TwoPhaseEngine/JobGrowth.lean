module
public import DCH.Unified.Merger.TwoPhaseEngine.JobSpace
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

variable {m : ℕ} {a z : SiteData} {q : PayloadQuery j.state j.a j.d}

theorem Space.pause (room : Space m (j::js) done) {stop : PayloadPause q}
    (park : Parked x sd τ (Phase.ready s w) t j w z stop) : Space m js (z::done) := by
  obtain ⟨bound,all⟩ := room
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := park
  refine ⟨?_,fun v mv => all v (.tail _ mv)⟩
  simp only [occupancy,DisjointCore.slots,List.map_cons,List.map_append,List.sum_append,
    List.length_append,List.sum_cons,List.length_cons,probes] at bound ⊢
  change _ + ((_ + (j.z.inner.length + _))) + _ ≤ _
  omega

theorem Space.split (room : Space m (j::js) done)
    (src : Source x sd τ s j w g n) (fork : Fork s t j w g n i l r)
    (free : q.colors.Uncolored (i+1)) (fit : Fits j c i free.real.2)
    (west : Written h l true a) (east : Written h r false z) :
    Space m (eastJob j c i free.real.2 z :: westJob j c i free.real.2 a :: js) done := by
  obtain ⟨bound,all⟩ := room
  obtain ⟨_,_,_,br,_⟩ := fork
  obtain ⟨_,hi,_,_,dec⟩ := br.descent free src.rows src.points
  have pay := dec c.origin.1 c.origin.1 (congrArg Prod.fst fit.1).le (congrArg Prod.fst fit.1).ge
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := west
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := east
  constructor
  · simp only [occupancy,DisjointCore.slots,List.map_cons,List.length_append,List.length_cons,
      List.map_append,List.sum_append,List.sum_cons,probes,Job.budget,eastJob,westJob,
      SiteEnd.point,Scan.finished,ite_true,Bool.false_eq_true,ite_false,br.xl,br.xr,
      List.length_take,List.length_drop] at bound pay ⊢
    omega
  intro u mu
  rcases List.mem_cons.mp mu with rfl|mu
  · exact br.handleR.storage
  rcases List.mem_cons.mp mu with rfl|mu
  · exact br.handleL.storage
  exact all _ (.tail _ mu)

theorem Pending.budget (p : Pending x sd τ j) :
    j.budget ≤ 2 * j.z.inner.length + 1 := by
  have sub : pendingVertices S j.a.point.1 j.d.point.1 ⊆
      (j.z.inner.map (Loc.eval τ)).toFinset := by
    rw [p.points,p.rows.points]
    intro v mv
    obtain ⟨m,lo,hi⟩ := Finset.mem_filter.mp mv
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨mem_upperChain.mpr (mem_vertexFinset.mp m),decide_eq_true ⟨lo.le,hi.le⟩⟩)
  have le := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [List.length_map] at le
  unfold Job.budget probeBudget
  omega

theorem pending_probes (p : ∀ j ∈ js, Pending x sd τ j) :
    probes js ≤ 2 * ((js.map Job.z).map fun z => z.inner.length).sum + js.length := by
  induction js with
  | nil => simp [probes]
  | cons a js ih =>
    have lt := ih (fun v m => p v (.tail _ m))
    have head := (p _ List.mem_cons_self).budget
    simp only [probes,List.map_cons,List.sum_cons,List.length_cons] at lt ⊢
    omega

end DCH.Unified.Merger.TwoPhaseEngine.Refine
