module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.SpineCore.CompareValue
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Compare
open DisjointCoreCreate.Bridge
variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {v p q : Loc} {d : Bool} {t : Params} {A I : Inputs} {b : BoundRec} {z : SiteData}

open DisjointCoreFront (Across)

def Uniform (x : Data) (t : Params) :=
  ∀ w, Supported x w → ∀ v ∈ x.all, Correct t w v

theorem uniform (x : Data) : ∀ᶠ t in levels, Uniform x t := by
  let vs := (x.all ++ (x.cuts false ++ x.cuts true).flatMap fun c => [c.left,c.right]).toFinset
  have sub {a : Loc} (m : x.hitPoint a) : a ∈ vs := by
    apply List.mem_toFinset.mpr
    rcases m with m|⟨c,n,e⟩
    · exact List.mem_append_left _ m
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,n,by simpa using e⟩)
  let os := insert (none : Option Loc) (vs.image some)
  have good : ∀ᶠ t in levels, ∀ a ∈ vs, ∀ b ∈ vs, ∀ q ∈ vs, ∀ r ∈ os, ∀ v ∈ vs,
      Correct t ⟨a,b,q,r⟩ v := by
    refine (eventually_all_finset vs).mpr fun a _ => (eventually_all_finset vs).mpr fun b _ =>
      (eventually_all_finset vs).mpr fun q _ => (eventually_all_finset os).mpr fun r _ =>
        (eventually_all_finset vs).mpr fun v _ => correct _ _
  filter_upwards [good] with t ok w hw v mv
  refine ok _ (sub hw.1) _ (sub hw.2.1) _ (sub hw.2.2.1) w.r ?_ v (sub (.inl mv))
  cases e : w.r with
  | none => exact Finset.mem_insert_self _ _
  | some a => exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (sub (hw.2.2.2 a e)))

/-- A single read-only comparison against a plain cell endpoint. The
selected endpoint uses its origin for pinning and its facing exit for
guard search. The two modes coincide for a transverse crossing. -/
theorem viewRuns {s : Mem} (live : ViewGraph x r base g tab) (mask : Mask g h (schedule x))
    (sp : Split s.heap h f) (cert : BareCertificate t A x) (pad : TieBookWrapper.Padded I A)
    (ok : Uniform x t) (mz : z ∈ x.both) (mb : b ∈ [z.lo,z.hi]) (mv : v ∈ x.all)
    {high : Bool} (useExit dir : Bool) {H : Finset Shortcut}
    {e : SiteEnd (A.side d).toFinset (A.side (!d)).toFinset H} (match_ : b.matches t high e)
    (cur : s.reg 13 = .ptr b.addr) (query : s.reg 0 = .ptr v.cache) :
    ∃ u, (routine high useExit dir).Runs s u (probe high useExit dir).cost s.size ∧
      u.heap = s.heap ∧ u.reg 14 = Shadow.bit (decide (Across dir (v.eval t) (place high useExit e))) := by
  have ac := viewAccess live mask sp
  obtain ⟨w,sup,src,val⟩ := arguments ac cert pad mz mb useExit match_
  obtain ⟨u,go,same,res⟩ := probe_runs dir cur query (ac.cache v (.inl mv))
    (ac.bound z mz b mb).1 src
  have eq : w.test dir v = decide (Across dir (v.eval t) (place high useExit e)) := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    exact ok w sup v mv dir _ val
  exact ⟨_,go,same,by rw [res,eq]⟩
theorem runs {s : Mem} (live : LiveGraph x r base g tab) (mask : Mask g h (schedule x))
    (sp : Split s.heap h f) (cert : BareCertificate t A x) (pad : TieBookWrapper.Padded I A)
    (ok : Uniform x t) (mz : z ∈ x.both) (mb : b ∈ [z.lo,z.hi]) (mv : v ∈ x.all)
    {high : Bool} (useExit dir : Bool) {H : Finset Shortcut}
    {e : SiteEnd (A.side d).toFinset (A.side (!d)).toFinset H} (match_ : b.matches t high e)
    (cur : s.reg 13 = .ptr b.addr) (query : s.reg 0 = .ptr v.cache) :
    ∃ u, (routine high useExit dir).Runs s u (probe high useExit dir).cost s.size ∧
      u.heap = s.heap ∧ u.reg 14 = Shadow.bit (decide (Across dir (v.eval t) (place high useExit e))) :=
  viewRuns live.view mask sp cert pad ok mz mb mv useExit dir match_ cur query

end Compare

end DCH.Unified.Merger.SpineCore.Init
