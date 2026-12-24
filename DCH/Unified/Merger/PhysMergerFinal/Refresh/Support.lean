module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Wall
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Queue
import Mathlib.Tactic

/-! Supply every stationary job in the physical mixed queue from the two refresh passes. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}
variable {y : SiteData} {n : ℕ} {v : State} {l : Line}
open Launch (oldInner oldOuter edited family End firstX lastX Trimmed Scanned)

variable {k : ℕ} {r : State} {x : SiteData}

open Launch (StampedAt Trail)
open Refine (Wall ReadBound FlagsAt)
variable {a : Enclosed w t} {g : Heap}

open Refresh (Ready Next Task Former Packet Walls Aligned Parcel Support)
open Mixed.Sweep (checked)
variable {old ys curr : List SiteData}

theorem Refresh.checked_flags (s : State) (b : Bool) (z : SiteData) : FlagsAt (checked b s z) z := by
  simp (disch := first | apply Fusion.slots_ne;decide | exact Fusion.apart _ _)
    [checked,Mixed.current,Mixed.putFlags,Fusion.reg_saved,Store.put,FlagsAt]

theorem Launch.Trail.probes (trail : Trail a g old ys)
    (edit : PerturbedEdit I K b p xs J G flip) (initial : Stamp.GuardedArchive w.x I K)
    (walls : Walls w) (both : ys.Forall₂ (Fixed.Both w) curr) :
    ∀ᶠ τ in levels, ∀ s : State, ys.Forall₂ (Next a s.heap τ) curr →
      ∀ j : Task w τ, j.z ∈ curr → Refresh.Ready a s.heap τ j →
        Refine.ProbeReady w.data (!b) τ w.ext (checked b s j.z) j := by
  induction trail generalizing curr with
  | empty =>
    cases both
    filter_upwards with τ
    simp
  | @reverse z old ys mem _ _ _ ih =>
    cases both with
    | cons _ tail =>
      filter_upwards [ih tail] with τ more
      intro s next j m ready
      cases next with
      | cons head rest =>
        rcases List.mem_cons.mp m with eq|m
        · have side := ready.pending.side
          rw [eq,(head.reverse mem).1,(Refresh.reverse_unused mem).1] at side
          cases b <;> contradiction
        exact more s rest j m ready
  | @forward z o old ys mem fate pay _ _ ih =>
    cases o with
    | none => exact ih both
    | some y =>
      change (y::ys).Forall₂ _ _ at both
      cases both with
      | cons steps tail =>
        filter_upwards [ih tail,fate.stamped mem (pay y rfl) edit initial walls steps] with τ more stamp
        intro s next j m ready
        change (y::ys).Forall₂ _ _ at next
        cases next with
        | cons head rest =>
          rcases List.mem_cons.mp m with eq|m
          · rw [←eq] at head stamp
            obtain ⟨res,guard⟩ := stamp (checked b s j.z) j rfl head ready
              (Refresh.checked_flags s b j.z)
            exact .stamped res guard
          exact more s rest j m ready

theorem Launch.Trail.support (trail : Trail a g old ys)
    (edit : PerturbedEdit I K b p xs J G flip) (initial : Stamp.GuardedArchive w.x I K)
    (walls : Walls w) (both : ys.Forall₂ (Fixed.Both w) curr) :
    ∀ᶠ τ in levels, ∀ (s : State) (prior : List (Former w τ)) (plans : List (Packet w τ)),
      ys.Forall₂ (Next a s.heap τ) curr → plans.flatMap Parcel.rows = curr →
      Aligned a s.heap τ prior plans → Support w τ s plans := by
  filter_upwards [trail.probes edit initial walls both] with τ probe
  intro s prior plans next rows aligned j m
  apply probe s next j _ (aligned.ready j m)
  rw [←rows]
  obtain ⟨plan,hp,hit⟩ := List.mem_flatMap.mp m
  refine List.mem_flatMap.mpr ⟨plan,hp,?_⟩
  cases plan with
  | reverse => contradiction
  | probe job _ _ =>
    obtain rfl := List.mem_singleton.mp hit
    exact List.mem_cons_self

end DCH.Unified.Merger.PhysMergerFinal.Start
