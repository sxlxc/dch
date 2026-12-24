module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Capture
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Order
import Mathlib.Tactic

/-! Recover a retired slot from the old decision bit and the empty result of the inward search. -/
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
variable {l u : End w τ} {j : Task w τ}
  {A B : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {X : ℝ}


def flag (r : Report) (back : Bool) (i : Fin 24) := (table r).extra (pos back i)
def hit (r : Report) (back : Bool) (i : Fin 24) := r.extra (index (pos back i) 0)

theorem same_flag {v v' : Word} (x : w.Decides z back v) (y : w.Decides z back v') :
    v = .nil ↔ v' = .nil := by
  obtain ⟨τ,⟨⟨e,m,_⟩,f⟩,_,g⟩ := (x.and y).exists
  exact (f _ m).1.trans (g _ m).1.symm

theorem miss {S T : Finset Point} {H : Finset Shortcut} {l r : ℝ} {vs ys : List Loc}
    (rev : Retire.Reversed S T l r)
    (res : Inward.Outcome g (!back) τ vs ys S T H (if back then r else l)
      (if back then l else r) X s) : bankRegs s 6 = .nil := by
  rcases res.result with done | ⟨e,q,eq,ok⟩
  · exact done.1
  have mem : e.point.1 ∈ Icc l r := by
    have h := res.range
    rw [eq]
    cases back
    · exact ⟨le_of_lt h.1,h.2⟩
    exact ⟨neg_le_neg_iff.mp h.2,(neg_lt_neg_iff.mp h.1).le⟩
  have on : e.point ∈ upperClosure T := (convex_upperClosure T).segment_subset
    ok.facing.1.1 ok.facing.2.1.1 ok.along
  exact ((rev.strict _ mem).not_ge (e.height.symm.trans_le (closure_iff_roof.mp on).2)).elim

theorem erase (book : Snapshot w t r) (mem : z ∈ stream false w.hist)
    (entry : w.sites[i.val]? = some z) (lost : Retire.Lost w z back n) :
    flag r false i = .nil ∧ hit r false i = .nil := by
  have dec := book.decisions z mem i entry false
  have nil : flag r false i = .nil := by
    obtain ⟨τ,⟨_,_,_,_,_,_,order,_⟩,rev,_,ok⟩ :=
      (w.ordered.and (lost.and dec)).exists
    obtain ⟨l,u,_,_,_,low,high,_⟩ := order.stationary_band mem
    have below := (rev l u low high).raw
    apply (ok l low).1.mpr
    refine (below.strict _ ⟨le_rfl,below.width.le⟩).trans_eq ?_
    cases l with
    | selected c => exact (RoofSite.vertex_height c.rays.vertex).symm
    | equality e => exact e.height.symm
  obtain ⟨s,_,scan,saved⟩ := book.saved false i z entry mem nil
  obtain ⟨τ,⟨_,_,_,_,_,_,order,_⟩,rev,ok⟩ := (w.ordered.and (lost.and scan)).exists
  obtain ⟨l,u,_,_,_,low,high,_⟩ := order.stationary_band mem
  obtain ⟨_,result,_⟩ := ok l u low high
  exact ⟨nil,(saved 0).trans (miss (back:=false) (rev l u low high).raw result)⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
