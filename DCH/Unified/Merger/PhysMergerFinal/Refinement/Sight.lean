module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Retired
import Mathlib.Tactic

/-! A surviving interval cannot have an exhausted inward scan. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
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

open Launch (Report Board Snapshot StageWidth Register treeSlot helper Refreshed baseHeap)
open FrontWire (Source Load pair)
open Mixed.Sweep (Wide WideMem mid enter)
open GuardWindowBridge Schedule
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}
variable {y : SiteData} {n : ℕ} {v : State} {l : Line}

variable {r : Report} {regs : Register} {a : Enclosed w t} {prior rows : List SiteData}
  {g : Heap} {k limit : ℕ}

open Launch (seekOnly selectTime regAt tableMem argReg Width StoreAt table)
open Probe (Count pos)
variable {i : Fin 24} {y₀ : StoreAt}

open Launch (Charge Paid refreshRate workspace)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Launch (End oldInner oldOuter edited family firstX lastX Found Holds index)
open Refresh (Origin Flank Ready Former Packet Parcel Task Clear)
open Set
variable {l rightEnd : End w τ} {j : Task w τ}
  {A B : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {X : ℝ}


def Recorded (w : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (r : Report) (i : Fin 24) (back : Bool) (l u : End w τ) : Prop :=
  flag r back i = .nil →
  ∃ s X, Holds r.extra (pos back i) s ∧ Found w τ back (firstX back l u) (lastX back l u) X s

def Available (a : Enclosed w t) (r : Report) (τ : Params) :=
  ∀ (i : Fin 24) (z : SiteData), w.sites[i.val]? = some z → z ∈ stream false w.hist →
    ∀ l u : End w τ, z.lo.matches τ false l → z.hi.matches τ true u →
      Refresh.Interval a τ z l u ∧ ∀ back, Recorded w τ r i back l u

theorem available (a : Enclosed w t) (book : Snapshot w t r) :
    ∀ᶠ τ in levels, Available a r τ := by
  unfold Available
  apply eventually_all.mpr
  intro i
  cases eq : w.sites[i.val]? with
  | none =>
    filter_upwards with τ z h
    cases h
  | some z =>
    by_cases mem : z ∈ stream false w.hist
    · have both : ∀ᶠ τ in levels, ∀ (back : Bool) (l u : End w τ),
          z.lo.matches τ false l → z.hi.matches τ true u → Recorded w τ r i back l u := by
        apply eventually_all.mpr
        intro back
        by_cases off : flag r back i = .nil
        · obtain ⟨s,_,scan,keep⟩ := book.saved back i z eq mem off
          filter_upwards [scan] with τ spec l u lo hi _
          obtain ⟨v,found,_⟩ := spec l u lo hi
          exact ⟨s,v,keep,found⟩
        filter_upwards with τ l u _ _ h
        exact (off h).elim
      filter_upwards [Refresh.interval a mem,both] with τ arc ready y found _ l u lo hi
      obtain rfl := Option.some.inj found
      exact ⟨arc l u lo hi,fun d => ready d l u lo hi⟩
    filter_upwards with τ y hit m
    obtain rfl := Option.some.inj hit
    exact (mem m).elim

theorem live_hit (arc : Refresh.Interval a τ z l rightEnd) (look : Recorded w τ r i back l rightEnd)
    (lost : flag r back i = .nil)
    {c : Refresh.Current w τ} (place : c.point.1 ∈ Icc l.point.1 rightEnd.point.1) :
    hit r back i ≠ .nil := by
  obtain ⟨s,_,hold,found⟩ := look lost
  intro nil
  have blank := (hold 0).symm.trans nil
  have rev := (Retire.exhaustion (back:=back) (lo:=l.point.1) (hi:=rightEnd.point.1)
    found blank).2.clipped arc.geo.roofSite
  exact (rev.strict _ place).not_ge (arc.geo.roofSite.endpoint_height c place)

theorem flag_iff (check : w.Decides z back (flag r back i))
    {c : Refresh.Current w τ} (side : Flank w τ z back c A) :
    flag r back i = .nil ↔ A ≠ [] := by
  rcases side with ⟨⟨v,off,d⟩,rfl⟩ | ⟨yes,_,_,_,rfl⟩
  · simp [same_flag check d,off]
  simp [same_flag check yes]

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
