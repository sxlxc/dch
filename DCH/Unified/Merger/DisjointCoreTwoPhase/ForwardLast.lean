module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PhaseOutputShape
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ForwardLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Phase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open Dispatch Crossing Fusion Cleanup
open scoped Classical

variable {s t a : State} {xs sites : List SiteData} {z : SiteData} {q : Queue}
    {spent k limit rays picks : ℕ}

def SavedSuffix (t : State) :=
  ∃ n d k w, saved t (arg 3) = .ptr n ∧ t.heap.lookup n = some (half true d k n w)

theorem Arrived.last_site (arr : Arrived s a z sites spent k)
    (last : pending (action z) sites = []) : SavedSite a := by
  obtain ⟨u,p,q,l,r,w,pop,out⟩ := arr.data
  generalize action z = act at out last
  cases out with
  | ordinary res | miss _ _ res => exact res.last_site last
  | hit _ res => simp [pending,hit_pending res] at last

theorem ForwardReach.last_header (seen : ForwardReach s xs t q)
    (ok : ForwardValid s xs limit rays picks) (start : xs ≠ []) (last : q.todo = []) :
    SavedSite t ∨ SavedSuffix t := by
  cases seen with
  | base => exact (start last).elim
  | @step u a t z tail done tested picked sites spent k prev arr go bank =>
    have site := arr.last_site (List.append_eq_nil_iff.mp last).1
    have readable : Readable a := by
      by_cases blank : saved u (arg 2) = .nil
      · exact arr.readable blank
      exact ok.pending prev blank arr
    rcases readable with blank|⟨n,d,m,w,cur,row⟩
    · exact .inl ((same_result go (commit_empty blank arr.bank.1)).symm ▸ site)
    by_cases finish : a.reg (port 0) = w
    · obtain ⟨v,run,_,hp,keep⟩ := commit_runs cur arr.bank.1 row finish
      rw [same_result go run]
      exact .inr ⟨n,d,m,_,by rw [keep];simp +decide,by rw [hp];exact Finmap.lookup_insert _⟩
    obtain ⟨run,keep,_⟩ := commit_pending cur arr.bank.1 row finish
    have h := ForwardReach.step prev arr go bank
    cases tail with
    | cons => simp [next] at last
    | nil =>
      simp only [next,List.append_nil] at h last
      rw [last] at h
      have nil := (ok.empty h).2
      rw [same_result go run,keep,cur] at nil
      cases nil

variable {S T : Finset Point} {H D : Finset Shortcut} {g f : Heap} {w : Word}
    {bs raw : List (SiteBand S T H)} {result}

theorem SavedSuffix.batch (a : SavedSuffix t)
    (rows : ReverseBatch t.heap (saved t (arg 3)) bs g w result) :
    ∃ e x, bs = [.reversed (.equality e) (.cut x)] ∧ result = none := by
  obtain ⟨n,d,k,y,top,lk⟩ := a
  rw [top] at rows
  generalize ht : t.heap = h at rows lk
  cases rows with
  | orphan => exact ⟨_,_,rfl,rfl⟩
  | cuts part data =>
    rw [part.read data.head] at lk
    have bad := congrFun (Option.some.inj lk) 6
    simp [siteRow,SiteData.flags,half] at bad
  | whole =>
    rw [Finmap.lookup_insert] at lk
    have bad := congrFun (Option.some.inj lk) 8
    cases bad
  | join streak | flush streak =>
    cases streak with
    | @mk _ h g v hi cut count f w job fresh own part more =>
      rw [Finmap.lookup_insert] at lk
      have eq := Option.some.inj lk
      have l : Word.ptr cut.addr = Word.ptr d.addr := congrFun eq 7
      have r : Word.ptr n = Word.ptr d.addr := congrFun eq 8
      apply False.elim
      apply fresh
      rw [Word.ptr.inj (r.trans l.symm),part.eq]
      simp [descriptor,single]

/-- In the forward loop the suffix commit can change the last band
after the final ordinary site was archived. -/
theorem ForwardReach.last_band {tab : CandidateTable T} {blocks : List (HeldSegment S D tab)}
    {zs : List SiteData} {rel : SiteBand S T H → SiteData → Prop}
    {mode : BandJob → HeldSegment S D tab → Prop}
    (seen : ForwardReach s xs t q) (ok : ForwardValid s xs limit rays picks)
    (start : xs ≠ []) (last : q.todo = [])
    (rows : CoalescingStack mode f rel t.heap (saved t (arg 3)) raw.reverse zs blocks) :
    (∃ p q, raw.getLast? = some (.ordinary (.normal p q))) ∨
    (∃ i j, raw.getLast? = some (.reversed (.cut i) (.cut j))) ∨
    ∃ e x, raw.getLast? = some (.reversed (.equality e) (.cut x)) := by
  have head := seen.last_header ok start last
  rw [← List.head?_reverse]
  generalize ht : t.heap = h, hp : saved t (arg 3) = v, hr : raw.reverse = bs at rows
  cases rows with
  | nil =>
    rcases head with ⟨_,_,_,_,ptr,_⟩|⟨_,_,_,_,ptr,_⟩ <;> cases hp.symm.trans ptr
  | ordinary => exact .inl ⟨_,_,rfl⟩
  | skip _ batch | pair _ batch _ _ =>
    rw [← ht,← hp] at batch
    rcases head with site|suffix
    · obtain ⟨i,j,rfl,_⟩ := site.reverse_batch batch
      exact .inr (.inl ⟨i,j,rfl⟩)
    obtain ⟨e,x,rfl,_⟩ := suffix.batch batch
    exact .inr (.inr ⟨e,x,rfl⟩)

end DCH.Unified.Merger.DisjointCoreTwoPhase.Phase
