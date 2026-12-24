module

public import DCH.Merger.HistoricalSlice
import Mathlib.Tactic

/-! Preserve the actual output splitter states of Phase I in their
stream order. The sum of their reopening credits is exactly the saved
term of the amortized proof, including old splitters that were resumed. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
variable {S T U V : Finset Point} {H K : Finset Shortcut}
local notation "End" => SiteEnd S T H
local notation "Old" => SiteEnd S V K
local notation "B" => SiteBand S T H

def SiteBand.pair : B → List (End×End) | .ordinary (.normal p q) => [(p,q)] | _ => []

inductive Ledger (t : CandidateTable S) : List (End×End) → ℕ → Type
  | nil : Ledger t [] 0
  | cons (a : Archived t p q) (more : Ledger t xs n) : Ledger t ((p,q)::xs) (a.cell.energy+n)

def Ledger.append {t : CandidateTable S} {xs ys : List (End×End)} {i j : ℕ}
    (l : Ledger t xs i) (r : Ledger t ys j) : Ledger t (xs++ys) (i+j) := by
  induction l with
  | nil => simpa using r
  | cons a rest ih => exact Nat.add_assoc .. ▸ Ledger.cons a ih

def SavedCredit (t : CandidateTable S) (bs : List B) (w : ℕ) := Nonempty (Ledger t (bs.flatMap SiteBand.pair) w)

theorem SavedCredit.append {t : CandidateTable S} {F G : List B} {a b : ℕ}
    (l : SavedCredit t F a) (r : SavedCredit t G b) : SavedCredit t (F++G) (a+b) := by
  obtain ⟨l⟩ := l
  obtain ⟨r⟩ := r
  exact ⟨List.flatMap_append ▸ l.append r⟩

theorem PayloadRun.savedCredit {W : EdgeWindows S U} {p q : End} {s bs n} (run : PayloadRun W p q s bs n)
    (t : CandidateTable S) (frame : CandidateFrame t p.point q.point s.rows) :
    SavedCredit t ((bs.map StoredBand.band).map .ordinary) (bs.map StoredBand.openCredit).sum := by
  have build (L : List (StoredBand S T H)) (all : ∀ z∈L, z∈bs) :
      SavedCredit t ((L.map StoredBand.band).map .ordinary) (L.map StoredBand.openCredit).sum := by
    induction L with
    | nil => exact ⟨.nil⟩
    | cons u us ih =>
      obtain ⟨tail⟩ := ih (fun v hv => all v (List.mem_cons_of_mem _ hv))
      cases u with
      | inverted e f => exact ⟨by simpa [StoredBand.band,StoredBand.openCredit,SiteBand.pair] using tail⟩
      | normal a b st =>
        obtain ⟨vf,fr⟩ := run.archives t frame a b st (all _ List.mem_cons_self)
        let head_ : Archived t a b := ⟨st,vf,fr⟩
        have entry := Ledger.cons head_ tail
        exact ⟨by simpa only [List.map_cons,List.sum_cons,List.flatMap_cons,SiteBand.pair,StoredBand.band,List.singleton_append,Archived.cell_energy] using entry⟩
  exact build bs (fun _ h => h)

theorem OpenExpenses.savedCredit {W : EdgeWindows S U} {p q : InitialEnd S T U H} {s bs z} {run : PayloadInitial W p q s bs}
    (cost : OpenExpenses W run z) (t : CandidateTable S) (frame : CandidateFrame t p.point q.point s) : SavedCredit t bs z.saved := by
  induction cost with
  | collapsed => exact ⟨.nil⟩
  | refined r _ _ _ _ => exact r.savedCredit t frame
  | allLeft => exact ⟨.nil⟩
  | allRight => exact ⟨.nil⟩
  | prefixStep _ _ e _ range _ _ _ ih => exact ih (frame.trimLow e.point range.1.le)
  | suffixStep _ _ e _ range _ _ _ ih =>
    simpa only [SavedCredit,Expenses.edge,List.flatMap_append,List.flatMap_cons,SiteBand.pair,List.flatMap_nil,List.nil_append,List.append_nil] using ih (frame.trimHigh e.point range.2.le)

theorem ResumeExpenses.savedCredit {W : EdgeWindows S U} {p q : PointCertificate S V K} {s : PayloadState S} {a b F z}
    {run : ResumeRun (T:=T) (H:=H) W (p:=p) (q:=q) s a b F} (cost : ResumeExpenses W s run z)
    (t : CandidateTable S) (frame : CandidateFrame t p.origin q.origin s.rows) : SavedCredit t F z.saved := by
  cases cost with
  | retained c d ep eq run _ _ _ _ => exact run.savedCredit t (by simpa only [SiteEnd.point,←ep,←eq] using frame)
  | @reopened _ _ _ _ a b inv o j cl _ _ left right =>
    have me : j.point=(s.rows.get o.i o.bound).p := by cases cl with | inside c eq => exact eq | inverted => rfl
    obtain ⟨l,r⟩ := frame.ssplit o.i o.bound
    exact (left.savedCredit t (by simpa only [a.point_eq,me] using l)).append
      (right.savedCredit t (by simpa only [b.point_eq,me] using r))

theorem CellExpenses.savedCredit {W : EdgeWindows S U} {p q : Old} {cell : StoredCell p q} {a b F z}
    {run : StoredCellRun (T:=T) (H:=H) W cell a b F} (cost : CellExpenses W run z)
    (t : CandidateTable S) (frame : cell.Framed t) : SavedCredit t F z.saved := by
  cases cost with
  | suspended _ _ _ _ _ _ _ _ _ paid => exact paid.savedCredit t frame
  | opened p q s rows edge ord a b r paid => exact paid.savedCredit t (by simpa only [a.point,b.point,StoredCell.Framed] using frame)

namespace Historical
variable {table : CandidateTable S}

theorem CellCost.savedCredit {W : EdgeWindows S U} {p q : Old} {c : Cell table p q} {a b F z es}
    {step : Step (T:=T) (H:=H) W c a b F} (cost : CellCost W step z es) : SavedCredit table F z.saved := by
  cases cost with
  | forward p q cell _ _ _ _ _ _ _ cost _ _ _ _ => exact cost.savedCredit table cell.cell_framed
  | reverse => exact ⟨.nil⟩

theorem Account.savedCredit {W : EdgeWindows S U} {p q : Old} {ss : Sites table p q} {arr a F z es}
    {pass : Pass (T:=T) (H:=H) W ss a arr F} (cost : Account W pass z es) : SavedCredit table F z.saved := by
  induction cost with
  | done => exact ⟨.nil⟩
  | step _ _ _ _ _ _ head _ back => exact head.savedCredit.append back

end Historical
end DCH.Merger
