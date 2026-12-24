module
public import DCH.Unified.Merger.TwoPhaseEngine.RouteRecord
public import DCH.Unified.Merger.TwoPhaseEngine.FrontAim
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay Fusion CertRefine Overlay
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {j : Job S T H} {js : List (Job S T H)}
  {y z : SiteData} {i m fuel cost : ℕ} {x : Data} {sd : Bool} {τ : Params}
  {c : PointCertificate S T H} {s : State} {base f : Heap} {done : List SiteData}

def walkLimit (T : Finset Point) (H : Finset Shortcut) :=
  Wing.rate * ((UpperChain (discretize T H)).length + 2)

/-- Per-job cursor walk fuel bounded locally by the job's own clipped-roof span,
eliminating any global hull-length (`UpperChain.length`) factor. -/
def jobWalkFuel (T : Finset Point) (H : Finset Shortcut) (j : Job S T H) :=
  Wing.rate * ((openColumns (UpperChain (discretize T H)) j.a.point.1 j.d.point.1 + 2) *
    (pendingVertices S j.a.point.1 j.d.point.1).card)

def walkCredit (T : Finset Point) (H : Finset Shortcut) (js : List (Job S T H)) :=
  (js.map (jobWalkFuel T H)).sum

/-- Pauses use no rays. A split consumes one strict interior vertex
and partitions the other possible pivots between its children. -/
def rayCount (jobs : List (Job S T H)) :=
  (jobs.map fun v => (pendingVertices S v.a.point.1 v.d.point.1).card).sum

theorem probes_eq (jobs : List (Job S T H)) :
    probes jobs = 2 * rayCount jobs + jobs.length := by
  induction jobs with
  | nil => rfl
  | cons v vs ih =>
    simp only [probes,rayCount,List.map_cons,List.sum_cons,List.length_cons,Job.budget,
      probeBudget] at ih ⊢
    omega

def Funded (x : Data) (sd : Bool) (τ : Params) (f base : Heap) (m : ℕ) : Context S T H :=
  fun s js done fuel => ∃ reserve,
    LiveJobs x sd τ f base m (discretize T H) (UpperChain T) s js done reserve ∧
    Second.Bracketed x sd τ s js ∧
      (0 < rayCount js → reserve + walkCredit T H js ≤ fuel)

theorem Fits.credit {hi : i < j.state.rows.size} (fit : Fits j c i hi)
    (a : Point) (y z : SiteData)
    (tight : ∀ p ∈ UpperChain (discretize T H), a.1 < p.1 → j.a.point.1 < p.1)
    (bound : 0 < rayCount (j::js) → cost + walkCredit T H (j::js) ≤ fuel)
    (le : openColumns (UpperChain T) c.left.1 c.right.1 ≤ cost) :
    let spent := openColumns (UpperChain T) c.left.1 c.right.1
    let rest := eastJob j c i hi z :: westJob j c i hi y :: js
    shotFuel T H a c ≤ fuel ∧
      (0 < rayCount rest → cost - spent + walkCredit T H rest ≤ fuel - shotFuel T H a c) := by
  have dec := budget_children c.rays.vertex
    (show c.origin.1 ∈ Set.Ioo j.a.point.1 j.d.point.1 from ⟨fit.2.1.1,fit.2.2.1⟩) le_rfl le_rfl
  simp only [probeBudget] at dec
  have hDec : (pendingVertices S j.a.point.1 c.origin.1).card +
      (pendingVertices S c.origin.1 j.d.point.1).card + 1 ≤
      (pendingVertices S j.a.point.1 j.d.point.1).card := by omega
  have hSplit := Historical.column_split (UpperChain (discretize T H)) fit.2.1.1.le fit.2.2.1.le
  have hWalk : openColumns (UpperChain (discretize T H)) a.1 c.origin.1 ≤
      openColumns (UpperChain (discretize T H)) j.a.point.1 c.origin.1 :=
    List.countP_mono_left fun p mp hp => by
      simp only [decide_eq_true_eq,Set.mem_Ioo] at hp ⊢; exact ⟨tight p mp hp.1,hp.2⟩
  have hPos : 0 < rayCount (j::js) := by simp only [rayCount,List.map_cons,List.sum_cons]; omega
  specialize bound hPos
  set R := openColumns (UpperChain (discretize T H)) j.a.point.1 j.d.point.1
  set RL := openColumns (UpperChain (discretize T H)) j.a.point.1 c.origin.1
  set RR := openColumns (UpperChain (discretize T H)) c.origin.1 j.d.point.1
  change RL + RR ≤ R at hSplit
  set k := (pendingVertices S j.a.point.1 j.d.point.1).card
  set kL := (pendingVertices S j.a.point.1 c.origin.1).card
  set kR := (pendingVertices S c.origin.1 j.d.point.1).card
  have hL : (RL + 2) * kL ≤ (R + 2) * kL := Nat.mul_le_mul_right _ (by omega)
  have hR : (RR + 2) * kR ≤ (R + 2) * kR := Nat.mul_le_mul_right _ (by omega)
  have hTot : (openColumns (UpperChain (discretize T H)) a.1 c.origin.1 + 2) +
      (RR + 2) * kR + (RL + 2) * kL ≤ (R + 2) * k := by
    calc _ ≤ (R + 2) + (R + 2) * kR + (R + 2) * kL := by omega
      _ = (R + 2) * (kL + kR + 1) := by ring
      _ ≤ (R + 2) * k := Nat.mul_le_mul_left _ hDec
  have hRate : Wing.rate * (openColumns (UpperChain (discretize T H)) a.1 c.origin.1 + 2) +
      jobWalkFuel T H (eastJob j c i hi z) + jobWalkFuel T H (westJob j c i hi y) ≤
      jobWalkFuel T H j := by
    change Wing.rate * _ + Wing.rate * ((RR + 2) * kR) + Wing.rate * ((RL + 2) * kL) ≤ Wing.rate * ((R + 2) * k)
    rw [←Nat.mul_add,←Nat.mul_add]; exact Nat.mul_le_mul_left Wing.rate hTot
  simp only [walkCredit,List.map_cons,List.sum_cons,shotFuel] at bound ⊢
  exact ⟨by omega,fun _ => by omega⟩

theorem Funded.pause {t : State} {w : Word} {q : PayloadQuery j.state j.a j.d}
    {k : ℕ} {stop : PayloadPause q} (a : Funded x sd τ f base m s (j::js) done fuel)
    (run : popProbe.Runs s t (k+64) (j.cap s))
    (park : Parked x sd τ (Phase.ready s w) t j w z stop) :
    Funded x sd τ f base m t js (z::done) fuel := by
  obtain ⟨credit,live,cur,cap⟩ := a
  refine ⟨credit,live.pause run park,cur.pause live.layout.1 park,?_⟩
  intro pos
  have leR : rayCount js ≤ rayCount (j::js) := Nat.le_add_left ..
  have leW : walkCredit T H js ≤ walkCredit T H (j::js) := by
    simp only [walkCredit,List.map_cons,List.sum_cons]; omega
  exact (Nat.add_le_add_left leW _).trans (cap (pos.trans_le leR))

end DCH.Unified.Merger.TwoPhaseEngine.Refine
