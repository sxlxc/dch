module
public import DCH.Unified.Merger.TwoPhaseEngine.FrontPatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f owned ext : Heap}
  {s t : SpineFront.FrontMem} {a : Anchors} {x data : Data} {lo hi : Loc}
  {rows : List (Bool × SiteData)} {l right : List ℕ} {vs : List Loc}
  (post : SpineFront.PostFront r I J K G u u' b flip p xs h f s t owned ext x data
    a lo hi rows l right vs)

open ColumnRay MergerBands RetireQueue SideQueue Opening

theorem mixed_reserve (rs : List (Bool × SiteData)) :
    archiveReserve (rs.map Prod.snd) =
      archiveReserve (stream false rs) + archiveReserve (stream true rs) := by
  have eq := ((collect rs).map siteReserve).sum_eq
  rw [List.map_append,List.sum_append] at eq
  exact eq

theorem patch_space (xs : List Point) :
    C_col_space * (3+xs.length) ≤ C_tp_space * (1+xs.length) := by
  unfold C_col_space C_tp_space
  omega

include post
/-- Combine the exact post-front credit and the opening charge, including
the reverse descriptors retained in historical order. -/
theorem front_open_budget {τ : Params} {e : Stage2Input τ (frontSource post)}
    {v : Opening.Mem} {y : State} {hist : List (Bool × SiteData)}
    {m k extra : ℕ} {gone : Finset ℕ}
    (eq : e.rows = rows) (order : OpenOrder e.toEngineInput v y hist m gone)
    (bill : k + archiveReserve (stream false hist) ≤
      archiveReserve (stream false rows) + surcharge m + extra) :
    SpineFront.workFront flip xs + k +
      archiveReserve (data.both.filter fun z => z.owner.isNone) +
      archiveReserve (hist.map Prod.snd) ≤
      x.reserve + SpineFront.C_front * (1+xs.length) + surcharge m + extra ∧
    m ≤ 4 * (((stream false rows).map fun z => z.entries.length).sum + 24) := by
  constructor
  · have credit := post.credit
    have rev := order.reverse
    rw [eq] at rev
    rw [mixed_reserve] at credit
    rw [post.plain,mixed_reserve,rev,show archiveReserve ((stream true rows).map reset) =
      archiveReserve (stream true rows) by rw [archiveReserve,List.map_map];rfl]
    omega
  obtain ⟨_,batch⟩ := order.opened
  rw [eq] at batch
  have le := batch.bound
  rw [List.map_map,List.length_map] at le
  have size : (stream false rows).length ≤ 24 := by
    rw [stream,List.length_map]
    exact List.length_filter_le .. |>.trans post.small.2
  exact le.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left size _))

end DCH.Unified.Merger.TwoPhaseEngine
