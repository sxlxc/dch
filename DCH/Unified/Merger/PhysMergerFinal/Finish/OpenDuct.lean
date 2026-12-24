module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenWeave
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAligned
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ClosedInterval
import Mathlib.Tactic

/-! The four possible combinations of open boundaries consume two old cells on each active side. -/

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
namespace EnclosedSpan
open DCH.Merger.Physical.PaperReplace.EqualityIndex Reestablish
variable {S T U : Finset Point} {H : Finset Shortcut} {tab : CandidateTable S}
  {l r : ℝ} {bs : List (SiteBand S T H)}
local notation "B" => SiteBand S T H

open GuardIndex ArchiveWindow
variable {R : Finset Shortcut} {v : Columns} {other : CandidateTable T}
  {sta edit : List SiteData} {x : Data} {tags : Links}


theorem guard_head {p : Point} (clean : SiteBand.Fused U p.1 r bs)
    (ok : roof (UpperChain S) p.1 ≤ roof (UpperChain U) p.1) :
    bandTip false p bs.head? = some p := by
  cases eq : bs.head? with
  | none => rfl
  | some x =>
    have mem : x ∈ bs := List.mem_of_mem_head? (by rw [eq];rfl)
    have sound := (clean.tiling.restrictions x mem).1
    have ends := clean.ends x mem
    cases x with
    | ordinary => rfl
    | reversed i j =>
      cases i with
      | equality => cases j <;> rfl
      | cut u =>
        have e : u = p.1 := ends.1 rfl
        exact (sound.1.not_ge (e ▸ ok)).elim

theorem guard_last {p : Point} (clean : SiteBand.Fused U l p.1 bs)
    (ok : roof (UpperChain S) p.1 ≤ roof (UpperChain U) p.1) :
    bandTip true p bs.getLast? = some p := by
  cases eq : bs.getLast? with
  | none => rfl
  | some x =>
    have mem : x ∈ bs := List.mem_of_mem_getLast? (by rw [eq];rfl)
    have sound := (clean.tiling.restrictions x mem).1
    have ends := clean.ends x mem
    cases x with
    | ordinary => rfl
    | reversed i j =>
      cases j with
      | equality => cases i <;> rfl
      | cut u =>
        have e : u = p.1 := ends.2 rfl
        exact (sound.2.1.not_ge (e ▸ ok)).elim

theorem empty_rows {op : Opposite (K:=R) other bs} {rows : List (Bool × SiteData)}
    (w : Weaves op sta edit rows) (e : bs = []) : rows = [] ∧ edit = [] := by
  subst bs
  cases op
  have h := List.map_eq_nil_iff.mp w.1
  exact ⟨h,w.2.2.symm.trans (by rw [h];rfl)⟩

open Block Assemble
variable {r₀ : Block.Frame (3+N)}
  (q : Routed r₀ y events div initial final s a elapsed work)
  {f₁ : First a (Finish.middle r₀) elapsed τ}

theorem joined_empty
    (d : Passage f₁ s y events div initial final work)
    (legal : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div) (old : Boundaries job.x)
    (low : Second.endpoints f₁.pass.ctx.toSlab (Reverse.bands f₁) false = none) :
    q.pass.result.fresh = [] ∧ q.pass.result.edit = [] := by
  let hist := (Reverse.history f₁).repaired
  apply empty_rows (weaves q d legal search old)
  rcases interior f₁.pass.ctx.w.faces.p.point f₁.pass.ctx.w.faces.q.point
      (SiteBand.fuse_correct hist.tiling hist.geometry.roofSite) with h|⟨_,_,h,_⟩
  · exact h.2.2
  cases low.symm.trans h

theorem filled_of_aligned {us vs leading trailing : List SiteData} {l r : Bool}
    (legal : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div) (old : Boundaries job.x)
    (run : Fuse.AlignedFill q us vs l r leading trailing) :
    Fuse.Filled q us vs l r (leading ++ revised q ++ trailing) := by
  filter_upwards [run] with t ok first d sp read m plan piece
  obtain ⟨ll,rr,al⟩ := ok first d sp read m plan piece
  exact ⟨ll,rr,al.returned _ (fun e => (joined_empty q d legal search old e).2)⟩

theorem replacement_placed {i j : SiteEnd T S R} {rows : List SiteData}
    (run : Fuse.Replacement τ i j other rows)
    (inc : Reflects τ T S R rows (through v tags)) :
    SpineCore.Interval v i.point.1 j.point.1 (rows.map (Incident.site tags)) := by
  obtain ⟨_,⟨cells,out⟩,same⟩ := run
  have al := fit_of_rows (transfer out same) inc
  have fit := stored_interval cells al (ys:=[]) (a:=j.point.1) .done
  rw [List.append_nil] at fit
  exact reindex fit (fun _ _ => ⟨rfl,rfl⟩)

end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
