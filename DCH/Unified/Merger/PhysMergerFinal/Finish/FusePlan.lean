module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseDurable
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseUnused
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical

open Historical DisjointCoreWindow
set_option maxHeartbeats 600000
variable {S T : Finset Point} {H R : Finset Shortcut}
  {ss us : List SiteData} {τ : Params} {m : MarkerGap S T H} {z : Point}

open Set Overlay GuardIndex
variable {K N : Finset Shortcut} {E F : Finset Point} {Z : Set ℝ}
  {gs : List (MarkerGap S T H)} {α β : ℝ}


variable {p q r : SiteEnd S T H} {tab : CandidateTable S} {s : Sites tab p q}

variable {V : Finset Point} {oldTab : CandidateTable V}
  {i j t y : SiteEnd S V H} {l r' : Point} {v : SpliceView}
  {all_ : Sites tab t y} {part : all_.Local i j} {prior : Opposite (K:=R) oldTab all_.bands}
  {n : ℕ} {patch : ArchivePatch part s n}

local notation "newRegion" => clippedRegion (upperClosure T) K
local notation "oldRegion" => clippedRegion (upperClosure T) H

open Exchange SpineCore.Seek
variable {x dst : Data} {d : Bool} {js : List Job}

/-- Geometry and spacing for one stream of requests. The old archive may
still include expired lines. The current family K precedes the sweep. -/
def Schedule (τ : Params) (x : Data) (d : Bool) (S T : Finset Point)
    (H K : Finset Shortcut) (js : List Job) :=
  ∃ (E : Finset Point) (gs : List (MarkerGap S T K)),
    DurableList τ E js gs ∧
    gs.Pairwise (fun u w => u.hi.1 ≤ w.lo.1) ∧
    (∀ m ∈ gs, ∀ z ∈ E, z.1 ∉ m.slab) ∧ Exits τ x d T E ∧
    (∀ N, Historical.Preserves S T K N E →
      Border.ProtectedEnds τ S T H N (History.plain x (!d))) ∧
    ∀ N, Restored K N gs →
      ArchiveSpacing τ S T N (History.plain x (!d))

theorem exits_from (s : Sites tab p q)
    (fit : List.Forall₂ (History.Corresponds τ) (Exchange.inside s) (History.plain x (!d)))
    (cross : ArchiveNames.Crossings x) :
    Exits τ x d T s.markerSet := by
  apply Exits.of_selected (Q:=s.certs) _ (by rw [Sites.marker_fields];exact Finset.subset_union_left)
  intro z mem hi k
  have no : z.owner = none := by
    by_contra bad
    have present : z.endAt hi ∈ [z.lo,z.hi] := by cases hi <;> simp [SiteData.endAt]
    exact Kind.noConfusion (((cross _ _ mem bad).2 _ present).1.symm.trans k)
  have present : z ∈ History.plain x (!d) :=
    List.mem_filter.mpr ⟨Data.mem_serial.mpr mem,by simp [no]⟩
  obtain ⟨t,mt,corr⟩ := row_of fit present
  cases hi
  · exact FourHits.selected_from ((s.index _).mpr (FourHits.first_record s mt)) corr.low k
  exact FourHits.selected_from ((s.index _).mpr
    (List.mem_cons_of_mem _ (recorded s mt))) corr.high k

theorem forward (h : FringeInput part prior v l r' T) (bracket : patch.Brackets l r')
    (eq : newRegion = oldRegion) (old : Apart T K) (hold : Braced p q R)
    (fit : List.Forall₂ (History.Corresponds τ) (Exchange.inside s) (History.plain x (!d)))
    (live : List.Forall₂ (History.Corresponds τ) (Exchange.inside patch.window.live) ss)
    (cross : ArchiveNames.Crossings x) : Schedule τ x d S T H K (jobs ss) := by
  have active := fun k (mk : k ∈ H) => (h.cuts k mk).shrink Set.Subset.rfl h.shrink
  have bracketed := of_braced hold s
  refine ⟨s.markerSet,targets patch eq,
    (durable_jobs _ (bracketed.localPart patch.window) patch.window.live_marks live).recast eq active,
    target_order _ _,fun g mg => (target_marks _ _ g mg).2.2,exits_from _ fit cross,?_,?_⟩
  · intro N ok
    apply protected_origins (s:=s) _ (show Historical.Preserves S T H N s.markerSet from
      ⟨active,ok.active,ok.apart,fun p mp w => ok.contacts _ mp (eq.symm ▸ w)⟩)
    obtain ⟨e,f,x,y,rfl,rfl,_⟩ := hold
    rw [←names_inside]
    simp only [SiteEnd.names,List.toFinset_nil,Finset.union_empty]
    exact names_origins (fit.imp fun _ _ row => row.low)
  intro N done
  exact (regular_archive _ hold fit (target_preserves _ _ active done)
    (target_density h bracket eq old done)).2

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
