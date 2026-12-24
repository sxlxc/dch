module

public import DCH.Merger.ReverseJobReady

public import DCH.Merger.Machine.ReplaceIndexedCall

/-! Derive the stationary link reads from stored labels, and persistence of the opposite selected origins from the very same phase budget. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {edge : Fields} {tags : Point → EdgeNames}

open ReverseJobs

structure CutStore where
  ranges : List CutGuard
  edge : Fields

def CutStore.Rep (store : CutStore) (target : Finset Point) (K : Finset Shortcut) :=
  (∀k∈K,k.effective target) ∧ Extents target K store.ranges ∧ Incidences store.ranges store.edge

variable {store : CutStore} {fixed : Point → EdgeNames}

def CutStore.Linked (store : CutStore) (s : SourceImage I) (d : Bool) (K : Finset Shortcut)
    (fixed : Point → EdgeNames) : Prop :=
  store.Rep (I.side (!d)).toFinset K ∧ ∀p∈UpperChain (discretize (I.side (!d)).toFinset K),NamesAt (cells (!d) s.A s.B) p (fixed p)

def Opened.reverseLinks (x : Opened s u p L) (fixed : Point → EdgeNames) :=
  ClipAccess.samples x.v.heap (headers s.l s.r (!d)) fixed

theorem RepairTrace.Checked.reverse_fields (ok : r.Checked lo hi csp)
    (stored : store.Linked s d u.K fixed) :
    ExtentStore T S u.K store.ranges store.edge ∧ ShortcutRuns.JumpTable S store.ranges (x.reverseLinks fixed) := by
  obtain ⟨entry⟩ := ok.start.entry
  obtain ⟨fr⟩ := ok.fringe
  obtain ⟨⟨active,index,inc⟩,valid⟩ := stored
  have same : x.post.chain (!d)=cells (!d) s.A s.B := by cases d <;> rfl
  have labels : ClipAccess.Tags (x.post.chain (!d)) (UpperChain (discretize S u.K))
      ((UpperChain (discretize S u.K)).map fixed) fixed := ⟨rfl,by rw [same];exact valid⟩
  have ps := entry.scene.points (!d)
  rw [fixedSide] at ps
  exact ⟨⟨fun k m => ⟨active k m,(fr.rev _ m).shrink fr.shrink Set.Subset.rfl⟩,index,inc⟩,
    labels.jump_table (entry.scene.sources (!d)) ps rfl index active index.separate⟩

theorem RepairTrace.Checked.kept (ok : r.Checked lo hi csp) (legal : LegalReplace I d p L) :
    Keeps u.rev r.slice.reverse := by
  have shown : x.post.view.old∈upperVertices (S∪V : Finset Point) := by
    simpa only [Finset.union_comm S V,side_union,x.post.old] using mem_upperChain.mp legal.exposed
  have inputs {a b : SiteEnd S T u.G} (sites : Sites u.table a b) : sites.selected⊆S := by
    have one (z : SiteEnd S T u.G) : selectionsAt z⊆S := by
      cases z with
      | equality => exact Finset.empty_subset _
      | selected c => exact Finset.singleton_subset_iff.mpr (upperVertices_subset _ c.rays.vertex)
    induction sites with
    | done => exact one _
    | step _ _ ih => exact Finset.union_subset (one _) ih
  obtain ⟨fr⟩ := ok.fringe
  intro c mc
  have now := live_origin fr shown c
  have here : c.origin∈V := upperVertices_subset _ c.rays.vertex
  have inside : c.origin∈interior (upperClosure ((J).side (!d)).toFinset) := by
    rw [fixedSide]
    exact interior_mono Set.inter_subset_left c.inside
  have saved := ok.bill.selections d c.origin (List.mem_toFinset.mp here) (List.mem_toFinset.mp now)
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ mc)) inside
  exact ⟨now,(Finset.mem_union.mp saved).resolve_left (fun m =>
    Finset.disjoint_left.mp fr.dis (inputs _ m) now)⟩

end DCH.Merger.Physical.PaperReplace
