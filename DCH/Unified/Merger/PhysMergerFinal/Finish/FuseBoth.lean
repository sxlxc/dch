module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseReturn
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseExecute
import Mathlib.Tactic



@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
set_option maxRecDepth 16384
namespace Fuse
open EnclosedSpan
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}


open GuardIndex
variable {ms ps qs : List SiteData} {h₀ g : Heap} {x : Data} {e : Bool}

theorem jobs_side (ov : SpineOverlay x h₀ g) (seq : spine x = ps ++ ms ++ qs) (d : Bool) :
    directed d (jobs ms) = jobs (Outlook.side ms (!d)) := by
  have next (z w : SiteData) (pre tail) (eq : ms = pre ++ z::w::tail) (kind : z.hi.kind = .established) :
      w.polarity = z.polarity := by
    apply consecutive ov (ws:=ps ++ pre) (ss:=tail ++ qs) _ kind
    simp only [seq,eq,List.append_assoc,List.cons_append]
  have yes := jobs_filter (!d) ms next
  rw [Bool.not_not] at yes
  exact yes
theorem planned (job : Work root I J K G u b flip p xs h f src out)
    {a : Start.Enclosed job mid}
    (edit : PerturbedEdit I K b p xs J G flip)
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    (x : Data) (ov : SpineOverlay x h₀ g)
    (seq : spine x = ps ++ ms ++ qs)
    (cross : ArchiveNames.Crossings x)
    (fam : ∀ t e, x.family t e = job.data.family t e)
    {tags : Relabel.Links} {l r : Bool} {sta body : List SiteData}
    (staRows : Outlook.side ms (!b) = Indexing.refresh tags sta)
    (editRows : Outlook.side ms b = Indexing.refresh tags body)
    (west : History.plain x (!b) =
      Indexing.refresh tags (Outlook.side us (!b) ++ (sta ++ Outlook.side vs (!b))))
    (east : History.plain x b = Indexing.refresh tags
      (EnclosedSpan.previous l (Outlook.side us b) ++ (body ++ EnclosedSpan.following r (Outlook.side vs b))))
    (next : ∀ᶠ t in levels, ∃ first : First a target elapsed t,
      EnclosedSpan.Rebuilt (s:=s) (y:=y) (events:=events) (div:=div) (initial:=initial) (final:=final) (work:=work)
        first us vs l r sta body) :
    ∀ᶠ t in levels, Planned t (painted t J G) job.x x (jobs ms) := by
  obtain ⟨_,_,past⟩ := job.post.slab
  filter_upwards [next,models past.logical,CutList.edit_stationary_iff edit,job.post.model.exact]
    with t rebuilt model stable geo
  obtain ⟨first,d,read,m,plan,piece,rows,replacement,rfl,rfl,one,two⟩ := rebuilt
  have fixed := (stable (!b)).mpr rfl
  obtain ⟨pair⟩ : Nonempty (History.Pair t (oldInner job t) (edited job t)
      (job.x.family t b) (job.x.family t (!b)) (History.plain x (!b)) (History.plain x b)) := by
    rw [west,east]
    exact plan.publishPair piece replacement tags _ _ rfl rfl one two
  obtain ⟨back,_⟩ := Border.rotated pair
  have split (e : Bool) : e = b ∨ e = !b := by cases b <;> cases e <;> simp
  constructor
  · intro e
    rcases split e with eq|eq
    · rw [eq]
      exact ⟨pair⟩
    rw [eq,PairOn,Bool.not_not]
    exact ⟨back⟩
  intro e
  rw [jobs_side ov seq]
  rcases split e with eq|eq
  · rw [eq,staRows]
    exact forward_rows first d model fixed cut m x tags west one cross
      (by rw [fam];exact (geo b).1.region) (by rw [fam];exact (geo b).1.apart)
  rw [eq,Bool.not_not,editRows]
  exact reverse_rows plan piece model fixed cut x tags east cross
    (by rw [fam];exact (geo (!b)).1.region) (by rw [fam];exact (geo (!b)).1.apart) back

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
