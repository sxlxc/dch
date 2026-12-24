module
public import DCH.Unified.Merger.ColumnRay.Fire
public import DCH.Merger.EventWork
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical
open DisjointCoreFront CertRefine PerturbCmp SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f : Rows} {sd back : Bool} {τ : Params} {j : Shot} {vs : List Loc}

def order (back : Bool) (vs : List Loc) := if back then vs.reverse else vs
def touched (x : Data) (sd back : Bool) (j : Shot) (vs : List Loc) :=
  order back ((order back vs).take (tests x sd back j vs))

def charged (τ : Params) (c : PointCertificate S T G) (x : Data) (sd back : Bool)
    (j : Shot) (vs : List Loc) :=
  (touched x sd back j vs).filter fun u => decide ((u.eval τ).1 ∈ Set.Ioo c.left.1 c.right.1)

theorem touched_sublist : (touched x sd back j vs).Sublist vs := by
  cases back
  · exact List.take_sublist _ _
  simpa only [List.reverse_reverse,touched,order,ite_true] using
    (List.take_sublist (tests x sd true j vs) vs.reverse).reverse

theorem charged_strict {u : Loc} (mem : u ∈ charged τ c x sd back j vs) :
    u ∈ touched x sd back j vs ∧ (u.eval τ).1 ∈ Set.Ioo c.left.1 c.right.1 := by
  simpa only [charged,List.mem_filter,decide_eq_true_eq] using mem

theorem charges_disjoint {c' : PointCertificate S T G} {x' sd' back' j' vs'}
    (ordered : c.right.1 ≤ c'.left.1) :
    (charged τ c x sd back j vs).Disjoint (charged τ c' x' sd' back' j' vs') := by
  intro u m n
  exact (charged_strict n).2.1.not_ge ((charged_strict m).2.2.le.trans ordered)

private theorem swept_le (us : List Loc) (d : Line) (y : Loc → Loc)
    (pass : ∀ u ∈ us, side d (y u) = true → (u.eval τ).1 ∈ c.interval) :
    let k := (Direct.swept (rayLine d) (us.map fun u => (y u).point)).length
    k ≤ closedColumns ((us.take k).map (Loc.eval τ)) c.left.1 c.right.1 + 1 := by
  induction us with
  | nil => simp [Direct.swept]
  | cons u us ih =>
    by_cases e : side d (y u) = true
    · have m := pass u List.mem_cons_self e
      have le := ih (fun a h => pass a (.tail _ h))
      unfold side at e
      unfold PointCertificate.interval at m
      simp only [List.map_cons,Direct.swept,e,ite_true,List.length_cons,List.take_succ_cons,
        closedColumns,List.countP_cons,decide_eq_true_eq,m] at le ⊢
      omega
    unfold side at e
    simp [Direct.swept,e]

theorem tests_charged (p : Plan x sd τ f c j back vs)
    (ord : vs.Pairwise (Before τ)) :
    tests x sd back j vs ≤ (charged τ c x sd back j vs).length + 3 := by
  have pass : ∀ u ∈ order back vs, side j.line (Direct.sample x sd back u) = true →
      (u.eval τ).1 ∈ c.interval := by
    intro u m e
    obtain ⟨sign,mem,a,q⟩ := p.roof u (by cases back <;> simpa [order] using m)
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
      (order back vs).map fun u => (Direct.sample x sd back u).point := by
    cases back <;> simp [Direct.samples,Direct.points,order]
  have closed : tests x sd back j vs ≤
      closedColumns ((touched x sd back j vs).map (Loc.eval τ)) c.left.1 c.right.1 + 1 := by
    unfold touched tests
    rw [eq]
    cases back
    · exact le
    simpa only [order,ite_true,List.map_reverse,closedColumns,List.countP_reverse] using le
  have sort := ord.sublist (touched_sublist (x:=x) (sd:=sd) (back:=back) (j:=j))
  have bound := closed_open_columns _ (List.pairwise_map.mpr sort :
    ((touched x sd back j vs).map (Loc.eval τ)).Pairwise fun a b => a.1 < b.1) c.left.1 c.right.1
  rw [openColumns,List.countP_map,List.countP_eq_length_filter] at bound
  exact closed.trans (Nat.add_le_add_right bound 1)

end DCH.Unified.Merger.ColumnRay
