module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenOutside
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PortRecovery
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginUpdate
import Mathlib.Tactic

/-! Lift the two suffix and prefix cuts on address lists to cuts of the original spine. -/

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

namespace Margin

private theorem nodup_lift {us vs seq : List SiteData}
    (nd : (seq.map SiteData.addr).Nodup)
    (a : us ⊆ seq) (b : vs ⊆ seq)
    (eq : us.map SiteData.addr = vs.map SiteData.addr) : us = vs := by
  induction us generalizing vs with
  | nil => simpa using eq
  | cons x xs ih =>
    cases vs with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨u,tail⟩ := List.cons.inj eq
      exact congrArg₂ List.cons
        (List.inj_on_of_nodup_map nd (a List.mem_cons_self) (b List.mem_cons_self) u)
        (ih (fun _ m => a (.tail _ m)) (fun _ m => b (.tail _ m)) tail)

private theorem wing_length {flag : Bool} {us : List SiteData}
    (win : Margin.Wing flag (us.map SiteData.addr)) : us.length = 2*flag.toNat := by
  rw [←List.length_map (f:=SiteData.addr)]
  cases flag
  · rw [show us.map SiteData.addr = [] from win]; rfl
  obtain ⟨i,j,h⟩ : ∃ i j, us.map SiteData.addr = [i,j] := win
  rw [h];rfl

theorem Scope.expanded (scope : Scope job) {left right : Bool}
    (l : Wing left (scope.us.map SiteData.addr))
    (r : Wing right (scope.vs.map SiteData.addr))
    (old : scope.gone ⊆ spine job.x)
    (mem : scope.gone ⊆ job.data.archive b) :
    ∃ us vs, Outlook.Expanded job scope.data.archive us scope.us scope.vs vs left right ∧
      scope.l = us.map SiteData.addr ∧ scope.r = vs.map SiteData.addr := by

  obtain ⟨a,c,cut⟩ := job.post.contiguous
  obtain ⟨al,cr⟩ := Boundary.names job cut
  obtain ⟨us,v₀,rfl,u₀,low⟩ := List.map_eq_append_iff.mp (al.symm.trans scope.left)
  obtain ⟨u₁,vs,rfl,high,v₁⟩ := List.map_eq_append_iff.mp (cr.symm.trans scope.right)
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  have nd := SpineBack.unique live.origin.choose_spec.1
  have west : v₀ = scope.us := nodup_lift nd
    (by intro z hz;rw [cut];simp [hz]) (fun _ m => old (List.mem_append_left _ m)) low
  have east : u₁ = scope.vs := nodup_lift nd
    (by intro z hz;rw [cut];simp [hz]) (fun _ m => old (List.mem_append_right _ m)) high
  obtain ⟨_,_,past⟩ := job.post.slab
  obtain ⟨_,cert⟩ := past.logical.cert.exists
  have polarity {z} (mz : z ∈ scope.gone) : z.polarity = b :=
    (cert.directions b).polarity z (ArchiveNames.old_site (mem mz)).1
  subst v₀ u₁
  exact ⟨us,vs,⟨cut,fun _ m => polarity (List.mem_append_left _ m),
    fun _ m => polarity (List.mem_append_right _ m),wing_length l,wing_length r,fun _ => rfl⟩,
    u₀.symm,v₁.symm⟩

end Margin

end DCH.Unified.Merger.PhysMergerFinal.Finish
