module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PlanCandidates
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete Cleanup
open scoped Classical

open Dispatch Fusion
variable {s t u : State} {z : SiteData} {l r w : Word} {act : Action}
    {xs sites : List SiteData} {spent : ℕ} {q : Phase.Queue}

/-- A nonempty drain finishes by saving a site header. Field 6 is the
site's flags and the marker is either blank or a self reference. -/
def Phase.SavedSite (t : State) : Prop :=
  ∃ y : SiteData, ∃ p next marker, saved t (arg 3) = .ptr y.addr ∧
    t.heap.lookup y.addr = some (siteRow y p next marker) ∧
    (marker = .nil ∨ marker = .ptr y.addr)

theorem LocalOutput.last_site (out : LocalOutput s u t z l r w act sites spent)
    (last : Phase.pending act sites = []) : Phase.SavedSite t := by
  cases out with
  | ray | reopen => simp [Phase.pending,Phase.archive] at last
  | walk result => simp [Phase.pending,Phase.hit_pending result] at last
  | terminal _ _ _ eq _ _ _ _ row _ _ _ link =>
    subst_vars
    exact ⟨Archive.suspend z .nil 0 ∅,_,_,_,link,row,.inl rfl⟩
  | reversed _ _ heap bank =>
    refine ⟨Walk.fragment z,saved u (arg 2),saved u (arg 3),.ptr z.addr,?_,?_,.inr rfl⟩
    · rw [bank,Function.update_self];rfl
    rw [heap];exact Finmap.lookup_insert _
  | probe heap ans _ bank =>
    rcases ans with ⟨_,root,k,h,rfl,_,_,lk,_⟩|⟨_,_,_,_,_,_,_,_,_,rfl,_⟩
    · refine ⟨Archive.suspend z root k h,_,_,.nil,?_,heap.symm ▸ lk,.inl rfl⟩
      rw [bank];simp [pushed];rfl
    simp [Phase.pending,Phase.archive] at last

theorem Phase.Reach.last_site (seen : Reach s xs t q) (start : xs ≠ []) (last : q.todo = []) :
    SavedSite t := by
  cases seen with
  | base => exact (start last).elim
  | step _ _ _ out _ => exact out.last_site (List.append_eq_nil_iff.mp last).1

theorem Phase.SavedSite.marker (a : SavedSite t) {i : ℕ}
    (ptr : saved t (arg 3) = .ptr i) :
    field t.heap i 6 ≠ .nil ∧ (field t.heap i 7 = .nil ∨ field t.heap i 7 = .ptr i) ∧
    field t.heap i 8 = .nil := by
  obtain ⟨y,p,next,m,eq,lk,tag⟩ := a
  obtain rfl := Word.ptr.inj (ptr.symm.trans eq)
  simp only [field,lk,Option.map_some,Option.getD_some]
  exact ⟨by change y.flags ≠ .nil; simp [SiteData.flags],tag,rfl⟩

theorem Phase.SavedSite.reverse_batch {S T H} {g : Heap}
    {bs : List (SiteBand S T H)} {result}
    (a : SavedSite t) (rows : ReverseBatch t.heap (saved t (arg 3)) bs g w result) :
    ∃ i j, bs = [.reversed (.cut i) (.cut j)] ∧ result = none := by
  generalize ht : t.heap = h, hp : saved t (arg 3) = v at rows
  have off {i : ℕ} (eq : saved t (arg 3) = .ptr i) {r : TieBookWrapper.Row}
      (lk : h.lookup i = some r) (nil : r 6 = .nil) : False := by
    apply (a.marker eq).1
    simp [field,ht,lk,nil]
  cases rows with
  | cuts => exact ⟨_,_,rfl,rfl⟩
  | orphan part data =>
    exact (off hp (part.read (TieBookWrapper.rightRead data.off (Finmap.lookup_insert _))) rfl).elim
  | whole => exact (off hp (Finmap.lookup_insert _) rfl).elim
  | join streak | flush streak =>
    cases streak with
    | mk => exact (off hp (Finmap.lookup_insert _) rfl).elim

/-- The direct drain used by Phase II can end only at an ordinary site
or a pair of cuts. Phase I uses ForwardReach and can end at a suffix. -/
theorem PhaseResult.last_band {S T H D} {tab : CandidateTable T}
    {blocks : List (HeldSegment S D tab)} {f : Heap} {zs : List SiteData}
    {rel : SiteBand S T H → SiteData → Prop} {mode : BandJob → HeldSegment S D tab → Prop}
    {raw : List (SiteBand S T H)} {rays picks work : ℕ}
    (res : PhaseResult s t xs q rays picks work) (start : xs ≠ [])
    (rows : CoalescingStack mode f rel t.heap (saved t (arg 3)) raw.reverse zs blocks) :
    (∃ p q, raw.getLast? = some (.ordinary (.normal p q))) ∨
    ∃ i j, raw.getLast? = some (.reversed (.cut i) (.cut j)) := by
  have site := res.visited.last_site start res.empty
  rw [← List.head?_reverse]
  generalize ht : t.heap = h, hp : saved t (arg 3) = v, hr : raw.reverse = bs at rows
  cases rows with
  | nil =>
    obtain ⟨_,_,_,_,ptr,_⟩ := site
    cases hp.symm.trans ptr
  | ordinary => exact .inl ⟨_,_,rfl⟩
  | skip _ batch | pair _ batch _ _ =>
    rw [← ht,← hp] at batch
    obtain ⟨i,j,rfl,_⟩ := site.reverse_batch batch
    exact .inr ⟨i,j,rfl⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
