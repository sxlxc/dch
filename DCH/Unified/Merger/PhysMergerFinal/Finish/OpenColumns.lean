module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAnchors
public import DCH.Unified.Merger.TwoPhaseEngine.ReverseBudget
import Mathlib.Tactic

/-! Charge clipped columns in either boundary run to the full fused reverse-volume bound. -/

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
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}

open Set GuardIndex DCH.Merger.Physical.PaperReplace.EqualityIndex Reestablish
variable {U : Finset Point} {l₀ h₀ : Point} {rows : List (SiteBand S T H)}

/-- Only the stationary phase loss is needed to charge all reversed portions,
including those reaching a cut at the boundary. -/
theorem fringe_volume {table : CandidateTable S} {other : CandidateTable V}
    {v : SpliceView} {p q a b : SiteEnd S V H} {all : Sites table a b}
    {edge : all.Local p q} {prior : Opposite (K:=R) other all.bands}
    (h : FringeInput edge prior v l₀ h₀ T)
    (tile : SiteBand.Tiling (discretize T H) p.point.1 q.point.1 rows)
    (short : edge.live.cuts.length ≤ 26) :
    Historical.volume (UpperChain (discretize S R)) rows ≤
      180 + ∑ v ∈ S, phaseDrop S V T ∅ ∅ 0 v := by
  have cuts (k : Shortcut) (mk : k∈H) := (h.cuts k mk).shrink (Subset.rfl : upperClosure S⊆_) h.shrink
  have rev (k : Shortcut) (mk : k∈R) := (h.rev k mk).shrink h.shrink (Subset.rfl : upperClosure S⊆_)
  have forward := RoofSite.on_domains h.gp h.dis cuts h.domain
  have reverse := RoofSite.on_domains (Finset.union_comm S T ▸ h.gp) h.dis.symm rev
    (fun x m => (h.domain x m).symm)
  have scan := second_reserve tile forward reverse cuts rev h.rev (fun x m => (h.domain x m).1) ∅ ∅ 0
  have prior_ := old_columns_le (K:=R) (V:=V) tile
  have before := edge.live.old_columns h.reverseSpaced h.marks h.oldGP h.oldDis
  have ten := edge.live.ten_markers h.edit h.left h.right
    (Sites.choice_wings edge h.left h.right h.first h.last)
    prior.selections h.reverseApart _ h.belongs
  apply scan.trans
  apply Nat.add_le_add
  · omega
  apply Finset.sum_le_sum
  intro v _
  split <;> simp

theorem all_fringes (first : First a target elapsed τ) :
    Second.volumeAt first.pass.ctx.toSlab (Reverse.bands first) ≤ 180 + damage job τ := by
  refine fringe_volume first.pass.ctx.fr (Reverse.history first).repaired.complete.1 ?_
  rw [←first.pass.ctx.w.faces.part.live.record_count,
    first.pass.ctx.w.faces.part.live.records_bands]
  exact first.pass.ctx.aligned.length_eq.trans_le (first.pass.ctx.small.trans (by decide))

def firstTip (p q : Point) (bs : List (SiteBand S T H)) :=
  (bandTip false p bs.head?).getD q

def lastTip (p q : Point) (bs : List (SiteBand S T H)) :=
  (bandTip true q bs.getLast?).getD p

theorem first_tip (clean : SiteBand.Fused U l₀.1 h₀.1 rows) (R : Finset Shortcut) :
    let z := firstTip l₀ h₀ rows
    z.1 ∈ Icc l₀.1 h₀.1 ∧
    openColumns (UpperChain (discretize S R)) l₀.1 z.1 ≤
      Historical.volume (UpperChain (discretize S R)) rows := by
  have idle : openColumns (UpperChain (discretize S R)) l₀.1 l₀.1 = 0 := by simp [openColumns]
  have same := And.intro (a:=l₀.1 ∈ Icc l₀.1 h₀.1) ⟨le_rfl,clean.tiling.span⟩
    (idle.trans_le (Nat.zero_le (Historical.volume (UpperChain (discretize S R)) rows)))
  unfold firstTip
  cases eq : rows.head? with
  | none => exact same
  | some band =>
    have hit := List.mem_of_mem_head? eq
    cases band with
    | ordinary => exact same
    | reversed s t =>
      cases s with
      | equality => cases t <;> exact same
      | cut x =>
        have fst : x = l₀.1 := (clean.ends _ hit).1 rfl
        subst x
        cases t with
        | equality e =>
          obtain ⟨_,_,lt,le⟩ := clean.tiling.restrictions _ hit
          exact ⟨⟨lt.le,le⟩,Historical.volume_of_band hit⟩
        | cut y =>
          have snd : y = h₀.1 := (clean.ends _ hit).2 rfl
          subst y
          exact ⟨⟨clean.tiling.span,le_rfl⟩,Historical.volume_of_band hit⟩

theorem last_tip (clean : SiteBand.Fused U l₀.1 h₀.1 rows) (R : Finset Shortcut) :
    let z := lastTip l₀ h₀ rows
    z.1 ∈ Icc l₀.1 h₀.1 ∧
    openColumns (UpperChain (discretize S R)) z.1 h₀.1 ≤
      Historical.volume (UpperChain (discretize S R)) rows := by
  have idle : openColumns (UpperChain (discretize S R)) h₀.1 h₀.1 = 0 := by simp [openColumns]
  have same := And.intro (a:=h₀.1 ∈ Icc l₀.1 h₀.1) ⟨clean.tiling.span,le_rfl⟩
    (idle.trans_le (Nat.zero_le (Historical.volume (UpperChain (discretize S R)) rows)))
  unfold lastTip
  cases eq : rows.getLast? with
  | none => exact same
  | some band =>
    have hit := List.mem_of_getLast? eq
    cases band with
    | ordinary => exact same
    | reversed s t =>
      cases t with
      | equality => cases s <;> exact same
      | cut y =>
        have snd : y = h₀.1 := (clean.ends _ hit).2 rfl
        subst y
        cases s with
        | equality e =>
          obtain ⟨_,le,lt,_⟩ := clean.tiling.restrictions _ hit
          exact ⟨⟨le,lt.le⟩,Historical.volume_of_band hit⟩
        | cut x =>
          have fst : x = l₀.1 := (clean.ends _ hit).1 rfl
          subst x
          exact ⟨⟨le_rfl,clean.tiling.span⟩,Historical.volume_of_band hit⟩

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
