module
public import DCH.Unified.Merger.DisjointCoreWindow.ScrubRow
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

open ArchivePath

def omitSite (s : Store R_win 10) : Option ℕ → Option ℕ
  | none => none
  | some i => if selected s i then none else some i

def omitHits (s : Store R_win 10) (a : HitSites) : HitSites := omitSite s ∘ a

def scrubIncident (s : Store R_win 10) (u : IncidentRec) : IncidentRec :=
  {u with originLeftSite := omitSite s u.originLeftSite,
          originRightSite := omitSite s u.originRightSite,hitSites := omitHits s u.hitSites}

def scrubCut (s : Store R_win 10) (c : Cut) : Cut := {c with hitSites := omitHits s c.hitSites}

variable {s : Store R_win 10} {i : ℕ} {q : Option ℕ} {x : Data} {tab : IncidentTable}

theorem omitted_iff : omitSite s q = some i ↔ q = some i ∧ ¬ selected s i := by
  cases q with
  | none => simp [omitSite]
  | some j =>
    by_cases e : j = i
    · subst j;by_cases m : selected s i <;> simp [omitSite,m]
    by_cases m : selected s j <;> simp [omitSite,m,e]

theorem clean_opt (s : Store R_win 10) (q : Option ℕ) :
    clean (sitePorts.map (windowBank s).reg) (optPtr q) = optPtr (omitSite s q) := by
  cases q with
  | none => simp [clean,optPtr,omitSite]
  | some i => by_cases m : selected s i <;> simp [clean,optPtr,omitSite,port_selection,m]

theorem cleaned_incident (s : Store R_win 10) (u : IncidentRec) :
    cleaned (sitePorts.map (windowBank s).reg) (siteFields false) (incidentRow u) =
      incidentRow (scrubIncident s u) := by
  funext j
  fin_cases j <;> first | rfl | exact clean_opt s _

theorem cleaned_cut (s : Store R_win 10) (c : Cut) (before tail : Word) :
    cleaned (sitePorts.map (windowBank s).reg) (siteFields true) (cutRow c before tail) =
      cutRow (scrubCut s c) before tail := by
  funext j
  fin_cases j <;> first | rfl | exact clean_opt s _

theorem omit_read (s : Store R_win 10) (a : HitSites) :
    HitSites.read (omitHits s a) = a.read.filter (fun i => decide (¬ selected s i)) := by
  have aux (xs : List (Option ℕ)) :
      (xs.map (omitSite s)).filterMap id =
        (xs.filterMap id).filter (fun i => decide (¬ selected s i)) := by
    induction xs with
    | nil => rfl
    | cons q xs ih =>
      cases q with
      | none => exact ih
      | some i =>
        by_cases m : selected s i
        · simpa [omitSite,m] using ih
        simpa [omitSite,m] using congrArg (List.cons i) ih
  rw [HitSites.read,omitHits,← List.map_ofFn]
  exact aux _

theorem hitList_exterior (s : Store R_win 10) (zs : List SiteData) (edge : Loc → Loc → Prop) :
    hitList (exterior s zs) edge = (hitList zs edge).filter (fun i => decide (¬ selected s i)) := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    unfold hitList exterior at *
    simp only [decide_not] at ih
    by_cases m : selected s z.addr <;> by_cases l : z.lo.hits edge <;>
      by_cases r : z.hi.hits edge <;> simp [m,l,r,ih]

theorem omitHits_exact (s : Store R_win 10) {a : HitSites} {zs : List SiteData}
    {edge : Loc → Loc → Prop} (perm : a.read.Perm (hitList zs edge)) :
    (HitSites.read (omitHits s a)).Perm (hitList (exterior s zs) edge) := by
  rw [omit_read,hitList_exterior]
  exact perm.filter _

end DCH.Unified.Merger.DisjointCoreWindow
