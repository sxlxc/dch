module
public import DCH.Unified.Merger.TwoPhaseEngine.RayLast
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay CertRefine Direct DisjointCoreTwoPhase.Scan
open scoped Classical

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {v u : Loc} {pre us : List Loc}

variable {vs : List Loc}
open Overlay

private theorem swept_le (us : List Loc) (d : Line) (y : Loc → Loc)
    (pass : ∀ u ∈ us, side d (y u) = true → (u.eval τ).1 ∈ c.interval) :
    let k := (Direct.swept (rayLine d) (us.map fun u => (y u).point)).length
    k ≤ DCH.Merger.closedColumns ((us.take k).map (Loc.eval τ)) c.left.1 c.right.1 + 1 := by
  induction us with
  | nil => simp [Direct.swept]
  | cons u us ih =>
    by_cases e : side d (y u) = true
    · have m := pass u List.mem_cons_self e
      have le := ih (fun a h => pass a (.tail _ h))
      unfold side at e
      unfold PointCertificate.interval at m
      simp only [List.map_cons,Direct.swept,e,ite_true,List.length_cons,List.take_succ_cons,
        DCH.Merger.closedColumns,List.countP_cons,decide_eq_true_eq,m] at le ⊢
      omega
    unfold side at e
    simp [Direct.swept,e]

theorem pinned_tests (p : Setup x sd τ f c j back)
    (roof : ∀ w ∈ vs, let y := Direct.sample x sd back w
      CorrectSign τ j.line y ∧ y.eval τ ∈ clippedRegion (upperClosure T) G ∧
      ahead back c.origin (w.eval τ) ∧ ahead back (w.eval τ) (y.eval τ))
    (ord : vs.Pairwise (Scan.Before τ)) :
    tests x sd back j vs ≤ (charged τ c x sd back j vs).length + 3 := by
  have pass : ∀ u ∈ ColumnRay.order back vs, side j.line (Direct.sample x sd back u) = true →
      (u.eval τ).1 ∈ c.interval := by
    intro u m e
    obtain ⟨sign,mem,a,q⟩ := roof u (by cases back <;> simpa [ColumnRay.order] using m)
    have dir : ahead back c.origin ((Direct.sample x sd back u).eval τ) := by
      cases back
      · exact le_trans a q
      exact le_trans q a
    have h := Direct.positive_column p.edge p.origin sign e dir mem
    cases back
    · exact ⟨c.origin_mem.1.trans a,le_trans q h.2⟩
    exact ⟨h.1.trans q,le_trans a c.origin_mem.2⟩
  have le := swept_le _ _ _ pass
  have eq : Direct.samples x sd back vs =
      (ColumnRay.order back vs).map fun u => (Direct.sample x sd back u).point := by
    cases back <;> simp [Direct.samples,Direct.points,ColumnRay.order]
  have closed : tests x sd back j vs ≤
      DCH.Merger.closedColumns ((touched x sd back j vs).map (Loc.eval τ)) c.left.1 c.right.1 + 1 := by
    unfold touched tests
    rw [eq]
    cases back
    · exact le
    simpa only [ColumnRay.order,ite_true,List.map_reverse,DCH.Merger.closedColumns,List.countP_reverse] using le
  have sort := ord.sublist (touched_sublist (x:=x) (sd:=sd) (back:=back) (j:=j))
  have bound := closed_open_columns _ (List.pairwise_map.mpr sort :
    ((touched x sd back j vs).map (Loc.eval τ)).Pairwise fun a b => a.1 < b.1) c.left.1 c.right.1
  rw [openColumns,List.countP_map,List.countP_eq_length_filter] at bound
  exact closed.trans (Nat.add_le_add_right bound 1)

end DCH.Unified.Merger.TwoPhaseEngine.Wing
