module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.History
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Inspect
import Mathlib.Tactic

/-! Recover the marked tape and the corresponding geometric reports simultaneously. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Decode
open Fusion Refine
open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)} {s v : State} {g h f : Heap} {b : Bool}
  {z : SiteData} {p q : Word} {j : Job S T H} {d : BandJob} {i : ℕ}
open GuardWindowBridge Schedule
variable {e f' : EdgeEquality S T H}
  {js more : List (Job S T H)} {os xs ys : List Op}
  {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
open Mixed.Sweep (Item sites)
variable {items : List (Item S T H)} {ds es : List Signal}
  {done : List SiteData} {prior fresh : List Event} {base frame : Heap}
open DisjointCoreBack
open Mixed.Sweep (added)
variable {x : Data} {t : State} {item : Item S T H}
  {a c k : ℕ} {loc : Point → Loc}

variable {d : Bool} {last : Heap} {zs : List SiteData} {later : List Event}
open CertRefine

open Refresh (SweepResult workJobs combine)

open DCH.Unified.JoinDelete

def NearBill (rs : List (Report S T H)) (tested picked : ℕ) :=
  ∃ entries : List (PhaseEvent S T H × Point),
    (entries.map Prod.fst : Multiset _) = reportEvents rs ∧ entries.length = picked ∧
    (∀ p ∈ entries, Nearest p) ∧ C_slice * tested ≤ (entries.map measured).sum + C_slice * rs.length

theorem NearBill.append {qs : List (Report S T H)} {u v : ℕ}
    (left : NearBill rs a c) (right : NearBill qs u v) :
    NearBill (rs ++ qs) (a+u) (c+v) := by
  obtain ⟨es,ex,lx,px,hi⟩ := left
  obtain ⟨fs,ey,ly,py,hj⟩ := right
  refine ⟨es ++ fs,?_,by rw [List.length_append,lx,ly],
    fun p m => (List.mem_append.mp m).elim (px p) (py p),?_⟩
  · rw [List.map_append,←Multiset.coe_add,ex,ey]
    simp [reportEvents]
  rw [List.map_append,List.sum_append,List.length_append,Nat.mul_add,Nat.mul_add]
  omega

theorem History.inspect (hist : History x d h τ W base s prior items frame t done fresh a c k) :
    ∃ rs ds, SweepResult τ W (items.flatMap workJobs) prior fresh done a c rs ∧
      Traced τ W items rs ds ∧
      Arrangement x d base frame fresh (saved s (arg 3)) (saved t (arg 3)) ds done ∧
      Retained items s.heap frame ds ∧ NearBill rs a c := by
  induction hist with
  | stop =>
    refine ⟨[],[],⟨.nil,Emissions.empty,⟨[],by simp [closedBands],.nil⟩,rfl,
      [],by simp [reportEvents],rfl,by simp,by simp,by simp⟩,.nil,
      ⟨⟨True.intro,rfl,by simp,by simp⟩,?_,by simp,rfl⟩,by simp [Decode.Retained],⟨[],by simp [reportEvents],rfl,by simp,by simp⟩⟩
    simp [dividers]
    exact ⟨by simp,by simp,by simp,fun _ _ rd => rd⟩
  | @step base frame last s t u prior item items ys zs fresh later a b c m k n one _ keep ih =>
    obtain ⟨qs,es,tail,trace,arr,old,near⟩ := ih
    cases one with
    | @reverse z grow pushed same stored =>
      have first := Arrangement.saved_site (x:=x) (d:=d) grow pushed
      refine ⟨qs,es ++ [.prior z],?_,.previous trace,first.append arr,?_,by simpa using near⟩
      · simpa only [List.flatMap_cons,workJobs,List.nil_append,List.append_nil,Nat.zero_add] using tail
      apply Retained.append _ old arr.rows.keep _ keep
      · intro w m
        obtain rfl := Signal.prior.inj (List.mem_singleton.mp m)
        exact ⟨List.mem_cons_self,stored⟩
      intro i m
      exact (grow.domain i).mpr (.inl (by simpa [Signal.ids] using m))
    | @scan j r ys fresh batch rs _ rest phy os entries reports cols _ _ parked pivots len starts
        pay part rows size physical keys marks turns park header twins clean =>
      have nonempty : 1 ≤ rs.length := by
        have le := List.Forall₂.length_eq reports
        simpa using le.le
      have first := Arrangement.scan keys park header twins clean
      have small : C_slice * sliceUnits (entries.map measured).sum ≤
          (entries.map measured).sum + C_slice * rs.length :=
        (sliceUnits_bound _).2.le.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ nonempty) _)
      refine ⟨rs ++ qs,es ++ os.map Signal.turn,combine (jobs:=[j])
        ⟨reports,cols,parked,rfl,entries,pivots,len,fun _ m => ⟨(starts _ m).1,(starts _ m).2.1⟩,(sliceUnits_bound _).1,small⟩ tail,
        .scan marks turns trace,first.append arr,?_,NearBill.append ⟨entries,pivots,len,starts,small⟩ near⟩
      apply Retained.append _ old arr.rows.keep _ keep
      · simp [Decode.Retained]
      intro i m
      exact (first.rows.domain _).mpr (.inl (by simp [m]))

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
