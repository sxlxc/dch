module
public import DCH.Unified.Merger.DisjointCoreWindow.RowStage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

def exterior (s : Store R_win 10) (zs : List SiteData) :=
  zs.filter fun z => decide (¬ selected s z.addr)
def extracted (s : Store R_win 10) (zs : List SiteData) :=
  zs.filter fun z => decide (selected s z.addr)

variable {s t : Store R_win 10} {a : Anchors} {x : Data} {z : SiteData}
  {zs : List SiteData} {lo hi : Loc}

theorem archive_split (s : Store R_win 10) (zs : List SiteData) :
    zs.Perm (exterior s zs ++ extracted s zs) := by
  induction zs with
  | nil => exact List.Perm.nil
  | cons z zs ih =>
    by_cases m : selected s z.addr
    · simpa [exterior,extracted,m] using (ih.cons z).trans List.perm_middle.symm
    simpa [exterior,extracted,m] using ih.cons z

theorem reserve_split (s : Store R_win 10) (x : Data) :
    archiveReserve (exterior s (x.archive false)) + archiveReserve (exterior s (x.archive true)) +
      archiveReserve ((extracted s x.both).map unowned) = x.reserve := by
  have both := (archive_split s (x.archive false)).append (archive_split s (x.archive true))
  have perm := ((List.perm_append_comm (l₁:=extracted s (x.archive false))
    (l₂:=exterior s (x.archive true))).append_right (extracted s (x.archive true))).append_left
      (exterior s (x.archive false))
  apply archiveReserve_partition
  simp only [List.append_assoc] at both perm
  simpa only [Data.both,extracted,List.filter_append,List.append_assoc] using both.trans perm

theorem extracted_iff (sel : ∀ i, selected s i ↔ relevant x lo a.pivot hi i) :
    z ∈ extracted s zs ↔ z ∈ zs ∧ relevant x lo a.pivot hi z.addr := by
  simp only [extracted,List.mem_filter,decide_eq_true_eq,sel]

theorem SavedPorts.selected_iff (ports : SavedPorts a (mainBank s) (mainBank t))
    (detail : (detailBank t).reg = (detailBank s).reg) (i : ℕ) :
    selected t i ↔ selected s i := by
  have hdr (j) := ports.other (headerPort j) (by simp [headerPort];omega)
    (.inr (by simp [headerPort])) (by simp [headerPort];omega)
  unfold selected
  simp_rw [hdr]
  unfold windowResults hitBank rightStore
  rw [show (detailBank t).extra (R:=35) (K:=54) = (detailBank s).extra (R:=35) (K:=54)
    by unfold Store.extra;rw [detail]]

end DCH.Unified.Merger.DisjointCoreWindow
