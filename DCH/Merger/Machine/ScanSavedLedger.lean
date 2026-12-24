module

public import DCH.Merger.ArchiveLedger
public import DCH.Merger.ForwardSearchSlots
import Mathlib.Tactic

/-! The Phase I ledger records the tokens of exactly those splitter pauses
that occurred in the scan. Inverted pieces contribute no forward slot. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Historical Overlay
variable {S T U : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S T G
local notation "Bnd" => SiteBand S T G

def Ledger.slots {xs : List (End × End)} {w : ℕ} : Ledger table xs w → List SearchSlot
  | .nil => []
  | .cons (p:=p) (q:=q) a more =>
    (p.point,q.point,numericToken a.saved,signal p,signal q)::more.slots

def SavedTape (t : CandidateTable S) (raw : List Bnd) (w : ℕ) (xs : List SearchSlot) : Prop :=
  ∃l : Ledger t (raw.flatMap SiteBand.pair) w,l.slots=xs

variable {xs ys : List SearchSlot} {F R : List (SiteBand S T G)} {w u : ℕ}

theorem SavedTape.credit (h : SavedTape table F w xs) : SavedCredit table F w :=
  ⟨h.choose⟩

theorem SavedTape.mk {ps : List (End × End)} (eq : F.flatMap SiteBand.pair=ps)
    (l : Ledger table ps w) (same : l.slots=xs) : SavedTape table F w xs := by
  subst ps
  exact ⟨l,same⟩

theorem SavedTape.empty (h : F.flatMap SiteBand.pair=[]) : SavedTape table F 0 [] :=
  SavedTape.mk h .nil rfl

theorem Ledger.join_slots {ps qs : List (End × End)} (l : Ledger table ps w) (r : Ledger table qs u) :
    ∃a : Ledger table (ps++qs) (w+u),a.slots=l.slots++r.slots := by
  induction l with
  | nil => rw [Nat.zero_add];exact ⟨r,rfl⟩
  | cons record _ ih =>
    obtain ⟨tail,same⟩ := ih
    rw [Nat.add_assoc]
    exact ⟨.cons record tail,congrArg (_::·) same⟩

theorem SavedTape.append (a : SavedTape table F w xs) (b : SavedTape table R u ys) :
    SavedTape table (F++R) (w+u) (xs++ys) := by
  obtain ⟨l,rfl⟩ := a
  obtain ⟨r,rfl⟩ := b
  obtain ⟨both,same⟩ := l.join_slots r
  exact SavedTape.mk List.flatMap_append both same

def StoredBand.slots : StoredBand S T G → List SearchSlot
  | .normal p q s => [(p.point,q.point,numericToken s,signal p,signal q)]
  | .inverted _ _ => []

theorem PayloadRun.savedTape {W : EdgeWindows S U} {p q : End} {s bs n}
    (run : PayloadRun W p q s bs n) (t : CandidateTable S) (frame : CandidateFrame t p.point q.point s.rows) :
    SavedTape t ((bs.map StoredBand.band).map .ordinary) (bs.map StoredBand.openCredit).sum
      (bs.flatMap StoredBand.slots) := by
  have build (L : List (StoredBand S T G)) (all : ∀z∈L,z∈bs) :
      SavedTape t ((L.map StoredBand.band).map .ordinary) (L.map StoredBand.openCredit).sum
        (L.flatMap StoredBand.slots) := by
    induction L with
    | nil => exact ⟨.nil,rfl⟩
    | cons z zs ih =>
      obtain ⟨tail,same⟩ := ih (fun v hv => all v (List.mem_cons_of_mem _ hv))
      cases z with
      | inverted e f =>
        simp only [List.map_cons,StoredBand.band,StoredBand.openCredit,List.sum_cons,Nat.zero_add,
          List.flatMap_cons,StoredBand.slots,List.nil_append]
        exact ⟨tail,same⟩
      | normal a b st =>
        obtain ⟨vf,fr⟩ := run.archives t frame a b st (all _ List.mem_cons_self)
        let head_ : Archived t a b := ⟨st,vf,fr⟩
        have eq := Archived.cell_energy head_
        simp only [List.map_cons,List.sum_cons,List.flatMap_cons,StoredBand.slots,List.singleton_append]
        rw [←eq]
        exact ⟨.cons head_ tail,congrArg (_::·) same⟩
  exact build bs (fun _ h => h)

end DCH.Merger
