module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Corridor
public import DCH.Unified.Merger.TwoPhaseEngine.CursorMark
import Mathlib.Tactic

/-! Count *clear* columns visited by the outward cursor walk. Each hop lands
on the next clear locator, unless it is already at the end of the lane. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Loc} {east : Bool}

open FingerTree24Mut (Item Tree24Model)
variable {vs : List Loc} {xs : List Item} {o : Heap} {d : Span}

open Contact (Bank)
open GuardWindowBridge Schedule

open Cursor (along)
open Direct
variable {v q v' q' : Loc} {ys : List Loc}

theorem increasing (lane : LaneAccess x sd h τ T) :
    (x.lane sd).Pairwise (fun a c => (a.eval τ).1 < (c.eval τ).1) := by
  have ord := upperChain_increasing T
  rw [←lane.chain.order,List.pairwise_map] at ord
  exact ord

theorem peek (lane : LaneAccess x sd h τ T) (east : Bool) (mem : v ∈ x.lane sd) :
    ∃ row, h.lookup v.addr = some row ∧
      ((row (if east then 1 else 3) = .nil ∧
        ∀ z ∈ x.lane sd, along east (z.eval τ) ≤ along east (v.eval τ)) ∨
       ∃ q ∈ x.lane sd, row (if east then 1 else 3) = .ptr q.addr ∧
         (DisjointCoreCreate.Bridge.Consecutive (x.lane sd) v q ∨ DisjointCoreCreate.Bridge.Consecutive (x.lane sd) q v) ∧
         SpineFront.LaneMark (x.lane sd) v (row 7) ∧
         along east (v.eval τ) < along east (q.eval τ) ∧
         ∀ y ∈ x.lane sd, along east (v.eval τ) < along east (y.eval τ) →
           along east (q.eval τ) ≤ along east (y.eval τ)) := by
  obtain ⟨pre,post,split⟩ := List.append_of_mem mem
  obtain ⟨row,lk,n,_,a,own⟩ := lane.pin.links _ _ _ split
  have ord := increasing lane
  rw [split] at ord
  refine ⟨_,lk,?_⟩
  cases east
  · induction pre using List.reverseRecOn with
    | nil =>
      refine .inl ⟨a,?_⟩
      intro z mz
      rw [split,List.nil_append] at mz
      rcases List.mem_cons.mp mz with rfl|my
      · exact le_rfl
      exact neg_le_neg ((List.pairwise_cons.mp ord).1 _ my).le
    | append_singleton pre q _ =>
      refine .inr ⟨q,by simp [split],?_,.inr ⟨pre,post,by simpa using split⟩,own,?_,?_⟩
      · change row 3 = _
        simp [a,last,List.getLast?_append,optPtr]
      · exact neg_lt_neg ((List.pairwise_append.mp ord).2.2 q (by simp) v List.mem_cons_self)
      intro y my lt
      rw [split] at my
      rcases List.mem_append.mp my with my | my
      · rcases List.mem_append.mp my with my | my
        · exact neg_le_neg ((List.pairwise_append.mp (List.pairwise_append.mp ord).1).2.2
            _ my _ List.mem_cons_self).le
        obtain rfl := List.mem_singleton.mp my
        exact le_rfl
      rcases List.mem_cons.mp my with rfl|my
      · exact (lt.false).elim
      exact (lt.asymm (neg_lt_neg ((List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ my))).elim
  cases post with
  | nil =>
    refine .inl ⟨n,?_⟩
    intro z mz
    rw [split] at mz
    rcases List.mem_append.mp mz with my|my
    · exact ((List.pairwise_append.mp ord).2.2 _ my _ List.mem_cons_self).le
    obtain rfl := List.mem_singleton.mp my
    exact le_rfl
  | cons q post =>
    refine .inr ⟨q,by simp [split],n,.inl ⟨pre,post,split⟩,own,?_,?_⟩
    · exact (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 q List.mem_cons_self
    intro y my lt
    rw [split] at my
    rcases List.mem_append.mp my with my|my
    · exact (lt.asymm ((List.pairwise_append.mp ord).2.2 _ my _ List.mem_cons_self)).elim
    rcases List.mem_cons.mp my with rfl|my
    · exact lt.false.elim
    rcases List.mem_cons.mp my with rfl|my
    · exact le_rfl
    exact ((List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).2).1 _ my).le

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
