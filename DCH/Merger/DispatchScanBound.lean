module

public import DCH.Merger.EndpointScanBound
import Mathlib.Tactic

/-! Sum every inverted-guard scan over the actual initial sites. Each
facing column or strictly outside inner origin is charged at most four
times, independently of the number of old sites in the working slab. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray
variable {S T U V : Finset Point} {H K : Finset Shortcut}
local notation "Old" => SiteEnd S V K
local notation "IE" => InitialEnd S T U H
local notation "C" => endpointColumns S U

theorem OpenExpenses.scans_bound {W : EdgeWindows S U} {p q : IE} {s F z} {run : PayloadInitial W p q s F}
    (ex : OpenExpenses W run z) : z.scans≤p.inversions+q.inversions := by
  induction ex with
  | collapsed => simp
  | refined => simp
  | allLeft => simp [InitialEnd.inversions]
  | allRight => simp [InitialEnd.inversions]
  | prefixStep _ _ _ _ _ _ _ _ ih | suffixStep _ _ _ _ _ _ _ _ ih =>
    dsimp only [Expenses.edge,InitialEnd.inversions] at ih ⊢; omega

theorem OpenExpenses.scan_paid {W : EdgeWindows S U} (tight : TightWindows W)
    {p q : IE} {s F z} {run : PayloadInitial W p q s F} (ex : OpenExpenses W run z) :
    z.visits≤z.scans*(C p.point.1 q.point.1+9) := by
  induction ex with
  | collapsed => simp
  | refined => simp
  | allLeft inner inv width no strict =>
    simpa only [InitialEnd.point,Nat.one_mul] using (failed_end_scan tight width.le (fun x h => strict x (Ioo_subset_Icc_self h))).1
  | allRight inner inv width no strict =>
    simpa only [InitialEnd.point,Nat.one_mul] using (failed_end_scan tight width.le (fun x h => strict x (Ioo_subset_Icc_self h))).2
  | @prefixStep F z a q s inner inv e hit range strict rest paid ih =>
    have mon := endpointColumns_mono (S:=S) (U:=U) range.1.le (le_refl q.point.1)
    have prior := Nat.mul_le_mul_left z.scans (Nat.add_le_add_right mon 9)
    have add := left_end_scan tight (range.1.le.trans range.2) range.2 hit (fun x h => strict x ⟨h.1.le,h.2⟩)
    change z.visits≤z.scans*(C e.point.1 q.point.1+9) at ih
    change z.visits+leftVisits W a.1 q.point.1≤(z.scans+1)*(C a.1 q.point.1+9)
    rw [Nat.add_mul,Nat.one_mul]
    omega
  | @suffixStep F z b p s inner inv e hit range strict rest paid ih =>
    have mon := endpointColumns_mono (S:=S) (U:=U) (le_refl p.point.1) range.2.le
    have prior := Nat.mul_le_mul_left z.scans (Nat.add_le_add_right mon 9)
    have add := right_end_scan tight (range.1.trans range.2.le) range.1 hit (fun x h => strict x ⟨h.1,h.2.le⟩)
    change z.visits≤z.scans*(C p.point.1 e.point.1+9) at ih
    change z.visits+rightVisits W p.point.1 b.1≤(z.scans+1)*(C p.point.1 b.1+9)
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem ResumeExpenses.scan_paid {W : EdgeWindows S U} (tight : TightWindows W) {p q : PointCertificate S V K} {s : PayloadState S}
    {a : Former p T U H} {b : Former q T U H} {F z} {run : ResumeRun W s a b F}
    (ex : ResumeExpenses W s run z) (rows : SliceRows p.origin q.origin s.rows) : z.visits≤4*(C p.origin.1 q.origin.1+9) := by
  cases ex with
  | retained => simp
  | @reopened F G m n a b inv o t cl l r left right =>
    have same : t.point=(s.rows.get o.i o.bound).p := by cases cl with | inside _ eq => exact eq | inverted => rfl
    have mem : s.rows.get o.i o.bound ∈ s.rows.items := by rw [←s.rows.atIndex]; apply List.getElem_mem
    obtain ⟨lo,hi⟩ := rows.contained _ mem
    have lcost := left.scan_paid tight
    have rcost := right.scan_paid tight
    simp only [a.point_eq,b.point_eq,same] at lcost rcost
    have ll := Nat.mul_le_mul_left m.scans (Nat.add_le_add_right (endpointColumns_mono (S:=S) (U:=U) (le_refl p.origin.1) hi) 9)
    have rr := Nat.mul_le_mul_left n.scans (Nat.add_le_add_right (endpointColumns_mono (S:=S) (U:=U) lo (le_refl q.origin.1)) 9)
    have count₁ := left.scans_bound
    have count₂ := right.scans_bound
    have clips (i : InitialEnd S T U H) : i.inversions≤1 := by cases i <;> simp [InitialEnd.inversions]
    have := clips a.endpoint; have := clips b.endpoint; have := clips t
    have cost := Nat.mul_le_mul_right (C p.origin.1 q.origin.1+9) (show m.scans+n.scans≤4 by omega)
    dsimp only [Expenses.reopen,Expenses.join]
    rw [Nat.add_mul] at cost
    omega

theorem CellExpenses.scan_paid {W : EdgeWindows S U} (tight : TightWindows W) {p q : Old} {c : StoredCell p q}
    {a : Updated T U H p} {b : Updated T U H q} {F z} {run : StoredCellRun W c a b F}
    (ex : CellExpenses W run z) : z.visits≤4*C p.point.1 q.point.1+36 := by
  cases ex with
  | suspended p q s rows gap colors a b r paid =>
    change z.visits≤4*C p.origin.1 q.origin.1+36
    have := paid.scan_paid tight rows
    omega
  | opened p q s rows edge ord a b r paid =>
    have bound := paid.scan_paid tight
    rw [a.point,b.point] at bound
    have count := paid.scans_bound
    have clips (i : InitialEnd S T U H) : i.inversions≤1 := by cases i <;> simp [InitialEnd.inversions]
    have := clips a.current; have := clips b.current
    have bank := Nat.mul_le_mul_right (C p.point.1 q.point.1+9) (show z.scans≤4 by omega)
    omega

theorem DispatchExpenses.scan_paid {W : EdgeWindows S U} (tight : TightWindows W) {p q : Old} {ss : StoredSites p q}
    {a : Updated T U H p} {arr F z} {pass : StoredDispatch W ss a arr F} (ex : DispatchExpenses W pass z) :
    z.visits≤4*C p.point.1 q.point.1+36*ss.cuts.length := by
  induction ex with
  | done => simp
  | @step F G l h p q r cell tail arr a b comp run rest front back ih =>
    have new := front.scan_paid tight
    have total := endpointColumns_split (S:=S) (U:=U) cell.order tail.order
    dsimp only [Expenses.join,StoredSites.cuts,List.length_cons]
    omega

theorem dispatch_payment {p q : Old} {ss : StoredSites p q} {a : Updated T U H p} {arr F}
    (pass : StoredDispatch (sharpWindows S U) ss a arr F) (model : RoofSite S T U H p.point.1 q.point.1) :
    ∃ z : Expenses, DispatchExpenses (sharpWindows S U) pass z ∧ z.rounds+z.saved+z.visits≤ss.energy+
      21*z.events+4*C p.point.1 q.point.1+41*ss.cuts.length := by
  obtain ⟨z,ex,bound⟩ := pass.expenses model
  have scans := ex.scan_paid sharpWindows_tight
  exact ⟨z,ex,by omega⟩

end DCH.Merger
