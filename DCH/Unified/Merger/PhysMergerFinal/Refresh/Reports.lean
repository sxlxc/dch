module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.QueueSpace
public import DCH.Unified.Merger.TwoPhaseEngine.MixedSweep
import Mathlib.Tactic

/-! Extract the geometric reports from the actual mixed sweep in the
order of the probes. The emitted and parked rows appear in stack order. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)
open Launch (oldInner oldOuter edited family End Scanned)
open CutList
open CertRefine.Seed (Contains)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z y : SiteData}
  {back : Bool} {s v : State} {τ : Params} {i : Fin 24} {n k : ℕ}
  {pre post : List SiteData}


open Launch (StampedAt Trail)
open ContactBand (Left Right Change)
open Refine (Job Straddles)
open OracleArray Set

variable {a : Enclosed w t} {g g' : Heap} {x : SiteData}
  {l r : End w τ} {c d : Current w τ}
  {e : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)}

open Refine (Report Reports PreparedJobs occupancy Space ProbeReady fitsStorage probes)
open Mixed.Sweep (Item checked sites)
variable {S V T : Finset Point} {H : Finset Shortcut}
  {plans : List (Parcel S T H)} {bands : List (SiteBand S V H)}
  {plans₀ : List (Packet w τ)} {prior : List (Former w τ)} {j : Task w τ}

open GuardWindowBridge Schedule DisjointCoreBack
open Refine (decisions Emissions reportEvents reportColumns closedBands sliceUnits sliceUnits_bound measured)
variable {base last : Heap} {W : EdgeWindows S (discretize T H)} {items : List (Item S T H)}
  {before fresh later : List Event} {ys zs : List SiteData} {tested picked : ℕ}
  {rs qs : List (Report S T H)}

def workJobs : Item S T H → List (Job S T H)
  | .previous _ => []
  | .stationary j _ => [j]

theorem Parcel.workJobs (plans : List (Parcel S T H)) :
    (plans.flatMap Parcel.items).flatMap Refresh.workJobs = plans.flatMap Parcel.jobs := by
  induction plans with
  | nil => rfl
  | cons plan ps ih =>
    rw [List.flatMap_cons,List.flatMap_append,ih,List.flatMap_cons]
    cases plan with
    | reverse o => cases o <;> rfl
    | probe => rfl

structure SweepResult (τ : Params) (W : EdgeWindows S (discretize T H))
    (jobs : List (Job S T H)) (before fresh : List Event) (ys : List SiteData)
    (tested picked : ℕ) (rs : List (Report S T H)) : Prop where
  reports : Reports W jobs rs
  columns : Emissions τ before (fresh ++ before) rs
  parked : ∃ bs : List (StoredBand S T H), (bs : Multiset _) = closedBands rs ∧
    List.Forall₂ (Refine.Matches τ) bs ys
  decisions : picked = Refine.decisions rs
  bill : ∃ entries : List (PhaseEvent S T H × Point),
    (entries.map Prod.fst : Multiset _) = reportEvents rs ∧ entries.length = picked ∧
    (∀ p ∈ entries, p.2 ∈ ClippedChain T ∅ ∧ p.2.1 ≤ p.1.pivot.p.1) ∧
    (entries.map measured).sum ≤ C_slice * tested ∧
    C_slice * tested ≤ (entries.map measured).sum + C_slice * rs.length

private theorem emissions (a : Emissions τ before (fresh ++ before) rs)
    (b : Emissions τ (fresh ++ before) (later ++ (fresh ++ before)) qs) :
    Emissions τ before ((later ++ fresh) ++ before) (rs ++ qs) := by
  obtain ⟨f,ef,df,cf⟩ := a
  obtain ⟨l,el,dl,cl⟩ := b
  obtain rfl := List.append_cancel_right ef
  obtain rfl := List.append_cancel_right el
  refine ⟨_,rfl,fun e m => (List.mem_append.mp m).elim (dl e) (df e),?_⟩
  rw [List.map_append,←Multiset.coe_add,cl,cf,add_comm]
  simp [reportColumns]

theorem combine {jobs extra : List (Job S T H)} {a b c d : ℕ}
    (x : SweepResult τ W jobs before fresh ys a b rs)
    (y : SweepResult τ W extra (fresh ++ before) later zs c d qs) :
    SweepResult τ W (jobs ++ extra) before (later ++ fresh) (zs ++ ys) (a+c) (b+d) (rs ++ qs) := by
  refine ⟨List.rel_append x.reports y.reports,emissions x.columns y.columns,?_,?_,?_⟩
  · obtain ⟨xs,ex,rx⟩ := x.parked
    obtain ⟨zs,ez,rz⟩ := y.parked
    refine ⟨zs ++ xs,?_,List.rel_append rz rx⟩
    rw [←Multiset.coe_add,ez,ex,add_comm]
    simp [closedBands]
  · rw [x.decisions,y.decisions]
    simp [decisions]
  obtain ⟨es,ex,lx,px,low,high⟩ := x.bill
  obtain ⟨fs,ey,ly,py,lo,hi⟩ := y.bill
  refine ⟨es ++ fs,?_,by rw [List.length_append,lx,ly],
    fun p m => (List.mem_append.mp m).elim (px p) (py p),?_,?_⟩
  · rw [List.map_append,←Multiset.coe_add,ex,ey]
    simp [reportEvents]
  · rw [List.map_append,List.sum_append,Nat.mul_add]
    exact Nat.add_le_add low lo
  rw [List.map_append,List.sum_append,List.length_append,Nat.mul_add,Nat.mul_add]
  omega

theorem history_reports (hist : Mixed.Sweep.History h τ W base s before items last v ys fresh
    tested picked k) :
    ∃ rs, SweepResult τ W (items.flatMap workJobs) before fresh ys tested picked rs := by
  induction hist with
  | stop =>
    exact ⟨[],.nil,Emissions.empty,⟨[],by simp [closedBands],.nil⟩,rfl,
      [],by simp [reportEvents],rfl,by simp,by simp,by simp⟩
  | step one _ ih =>
    obtain ⟨qs,tail⟩ := ih
    cases one with
    | reverse =>
      simp only [List.flatMap_cons,workJobs,List.nil_append,List.append_nil,Nat.zero_add] at tail ⊢
      exact ⟨qs,tail⟩
    | @scan j m ys fresh batch rs _ rest phy entries reports cols _ _ parked pivots len starts =>
      have nonempty : 1 ≤ rs.length := by
        have le := List.Forall₂.length_eq reports
        simpa using le.le
      refine ⟨rs ++ qs,combine (jobs:=[j])
        ⟨reports,cols,parked,rfl,entries,pivots,len,starts,(sliceUnits_bound _).1,?_⟩ tail⟩
      exact (sliceUnits_bound _).2.le.trans
        (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ nonempty) _)

theorem reports (hist : Mixed.Sweep.History h τ W base s before (plans.flatMap Parcel.items)
    last v ys fresh tested picked k) :
    ∃ rs, SweepResult τ W (plans.flatMap Parcel.jobs) before fresh ys tested picked rs := by
  rw [←Parcel.workJobs]
  exact history_reports hist

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
