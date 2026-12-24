module
public import DCH.Unified.Merger.TwoPhaseEngine.ResidentMove
public import DCH.Unified.Merger.TwoPhaseEngine.ReverseResident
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


variable {m fuel k : ℕ} {U : Finset Point} {L : List Point} {ext : Heap} {z : SiteData}
  {q : PayloadQuery j.state j.a j.d}

structure LaneAccess (x : Data) (sd : Bool) (ext : Heap) (τ : Params) (S : Finset Point) : Prop where
  chain : ChainAt (x.lane sd) τ S
  pin : PinnedLane x ext sd
  cache : ∀ v ∈ x.lane sd, Access.Cache ext v
  accurate : Access.AccurateLane ext (x.lane sd) τ

def LiveJobs (x : Data) (sd : Bool) (τ : Params) (ext base : Heap)
    (m : ℕ) (U : Finset Point) (L : List Point) : Context S T H :=
  fun s js done fuel =>
    Active x sd τ base (peak base m) U L s js done fuel ∧ Space m js done ∧
    Siblings x sd ext s js

theorem LiveJobs.layout (a : LiveJobs x sd τ ext base m U L s js done fuel) :
    Layout base s js done ∧ s.size ≤ peak base m :=
  ⟨a.1.1,a.1.2.1⟩

theorem LiveJobs.ready (a : LiveJobs x sd τ ext base m U L s (j::js) done fuel)
    (inc : Seed.Contains ext base) (lane : LaneAccess x sd ext τ S) :
    j.cap s ≤ peak base m ∧
    Nonempty (PayloadQuery j.state j.a j.d) ∧ ∃ w g n, Source x sd τ s j w g n := by
  obtain ⟨⟨pre,_,_,pending,_⟩,space,res⟩ := a
  exact ⟨space.cap pre,(pending _ List.mem_cons_self).source pre inc
    (res _ List.mem_cons_self) lane.chain lane.pin lane.cache lane.accurate⟩

theorem LiveJobs.pause (a : LiveJobs x sd τ ext base m U L s (j::js) done fuel)
    {stop : PayloadPause q} (run : popProbe.Runs s t (k+64) (j.cap s))
    (park : Parked x sd τ (Phase.ready s w) t j w z stop) :
    LiveJobs x sd τ ext base m U L t js (z::done) fuel :=
  ⟨a.1.pause (a.2.1.cap a.1.1) run park,a.2.1.pause park,a.2.2.pause a.1.1 park⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
