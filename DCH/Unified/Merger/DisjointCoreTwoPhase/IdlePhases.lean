module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ExactOutput
public import DCH.Unified.Merger.DisjointCoreTwoPhase.IdleRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

variable {side : Bool}

open Engine Fusion GuardWindowBridge Schedule PerturbCmp Filter DisjointCoreBack

variable {s : State} {d : WindowData} {J : Inputs} {G : Finset Point} {old : ℕ}

/-- With no opened sites or joins, both dispatch loops preserve the heap
and all the retirement cursors. -/
theorem idle_phases (side : Bool) (input : OpenedFrame s d J G old []) :
    ∃ v w, phaseOneRoutine.Runs s s 1 s.size ∧ (fuseAllRoutine side).Runs s v 9 s.size ∧
      (phaseTwoRoutine side).Runs v w 17 s.size ∧ w.heap = s.heap ∧ Preserved s w := by
  have start := Phase.valid_nil input.head input.zero
  obtain ⟨u,a,i,first,res⟩ := phaseOneRoutine_runs_regular start (by
    intro t z tail done a b seen
    obtain ⟨_,eq⟩ := seen.from_nil
    cases eq)
  obtain ⟨rfl,rfl⟩ := res.visited.from_nil
  have layout := phaseOne_to_fuse_nil res input.jobs_nil
  obtain ⟨g,tape,part⟩ := layout.rows
  obtain ⟨v,xs,ys,k,join,made,_,len,stop,list,chain,zero,_,fee⟩ :=
    fuseAllRoutine_runs side tape part layout.paths
  have hp : v.heap = u.heap := by
    generalize e : v.heap = h at made ⊢
    cases made
    rfl
  have reverse := fuse_to_phaseTwo_nil (show Fused side v u.heap [] xs ys from
    ⟨made,stop,list,chain,zero⟩)
  rw [List.length_eq_zero_iff.mp len,List.reverse_nil] at reverse
  obtain ⟨w,b,j,two,done_⟩ := phaseTwoRoutine_runs reverse
  have sz : v.size = u.size := congrArg (fun h : Heap => h.keys.card) hp
  have firstCost : i ≤ 1 := res.bill.trans (by simp [Phase.input,archiveReserve])
  have joinCost : k ≤ 9 := by
    have h := Nat.le_add_right k (archiveReserve xs)
    exact (h.trans (Nat.le_add_right _ _)).trans (fee.trans (by simp [Fusion.credit,charges]))
  obtain ⟨eq,rfl⟩ := done_.visited.from_nil
  have lastCost : j ≤ 1 := done_.bill.trans (by simp [Phase.input,archiveReserve])
  refine ⟨v,w,first.mono firstCost le_rfl,join.mono joinCost (by simp [space]),
    two.mono (by omega) sz.le,?_,?_⟩
  · rw [eq];exact hp
  rw [eq]
  exact layout.preserved join

/-- The idle machine returns the original heap and the saved directory.
The empty schedule is valid precisely when the edit introduces no new equality. -/
theorem twoPhaseCoreRoutine_runs_idle (side : Bool) {I : Inputs} {K : Finset Point} {L : List Point}
    {xs ys : List SiteData} {A B : Params → List Point} {U V : Params → Finset Shortcut}
    (input : OpenedFrame s d J G old [])
    (geo : ∀ᶠ τ in levels, (painted τ J G).equalities ⊆ (painted τ I K).equalities)
    (ready : ∀ z ∈ xs ++ ys, Clean s.heap z)
    (left : ∀ᶠ τ in levels, Archive.Publication τ (A τ) (B τ) (V τ) xs)
    (right : ∀ᶠ τ in levels, Archive.Publication τ (B τ) (A τ) (U τ) ys) :
    ∃ t, (twoPhaseCoreRoutine side).Runs s t 114 s.size ∧ t.heap = s.heap ∧
      ∀ᶠ τ in levels, TwoPhaseOutput t τ (A τ) (B τ) (U τ) (V τ) xs ys [] I J K G L := by
  obtain ⟨t,go,hp,_,f,_,queue⟩ := idle_run side input
  refine ⟨t,go,hp,?_⟩
  filter_upwards [left,right] with τ a b
  exact ⟨a.certified,b.certified,by rw [hp];exact ready,⟨f,f,queue⟩,
    geo.mono fun _ h => schedule_empty_iff.mpr h,Nat.zero_le _⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
