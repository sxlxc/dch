module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Road
public import DCH.Unified.Merger.TwoPhaseEngine.FrontScan
import Mathlib.Tactic

/-! The forward index uses raw lane paths for contact searches. Selection uses exposed representatives, so no guard clearance is required. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Ribbon
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Name)
open PerturbCmp Overlay Filter CutList ColumnRay DisjointCoreTwoPhase
open scoped Classical


open Refine
structure Locator (x : Data) (sd : Bool) (τ : Params) (loc : Point → Loc) : Prop where
  inverse : ∀ a ∈ x.lane sd, loc (a.eval τ) = a

structure Scanner (x : Data) (sd : Bool) (τ : Params) (h : Heap)
    (S T : Finset Point) (H : Finset Shortcut) (loc : Point → Loc) : Prop where
  contact : Contact.Input x sd h τ S T H loc
  lanes : ∀ d, SpineFront.LaneRows h d (x.lane d)
  cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T)
  clipped : Surface x (!sd) h τ T H ∧ Wing.ClippedSigns h x (!sd) τ

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f owned ext : Heap}
  {s t : SpineFront.FrontMem} {a : Anchors} {x data : Data} {lo hi : Loc}
  {rows : List (Bool × SiteData)} {l right : List ℕ} {vs : List Loc}
  (post : SpineFront.PostFront r I J K G u u' b flip p xs h f s t owned ext x data
    a lo hi rows l right vs)

include post

open CertRefine Fusion Refine MergerBands MergerCharges ArchiveWindow Second

theorem front_scan_data (legal : J.Legal) :
    ∀ᶠ τ in levels,
      let S := ((painted τ J G).side (!b)).toFinset
      let T := ((painted τ J G).side b).toFinset
      let H := x.family τ b
      ∃ loc, Locator data b τ loc ∧
        Scanner data (!b) τ ext S T H loc := by
  filter_upwards [front_access post legal,post.model.exact,
    Contact.guards post.pins b,Wing.clipped_signs ext data b,Stage2Input.ofPostFront post legal,
    Contact.signs (data.lane (!b)) (data.lane b)] with τ access now gds sg pre signs
  intro S T H
  obtain ⟨e,_⟩ := pre
  have cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T) :=
    fun k m => (e.fr.cuts k m).shrink Set.Subset.rfl e.fr.shrink
  obtain ⟨loc,inv,roads⟩ := Contact.direct_road (access b) lo
  have input : Contact.Input data (!b) ext τ S T H loc := by
    refine ⟨access _,?_,?_,?_,cuts,?_,e.fr.gp,e.fr.dis⟩
    · rw [Bool.not_not];exact access _
    · intro east
      have walk := roads east
      have mem (a) (m : a ∈ ClippedChain T ∅) := walk.mem a ((Contact.raw_chain T) ▸ m)
      refine ⟨fun _ m => walk.eval _ ((Contact.raw_chain T) ▸ m),
        fun _ m => (access b).pin.caches _ (mem _ m),?_⟩
      intro a b arc
      rw [Wing.Arc,Contact.raw_chain] at arc
      exact walk.step _ _ arc
    · rw [Bool.not_not,Contact.raw_chain];exact (roads true).mem
    rw [Bool.not_not];exact signs
  have valid : ∀ k ∈ data.cuts b, (k.left.eval τ).1 < (k.right.eval τ).1 := by
    intro k mk
    obtain ⟨_,_,br,_,_⟩ := gds k mk
    obtain ⟨w,mw,own⟩ := br.nonempty
    obtain ⟨_,ev,_⟩ := ((now b).2.2 w mw k mk).mp own
    unfold SymbolicCreate.SymShortcut.evalOption at ev
    split at ev
    · assumption
    · contradiction
  have surf : Surface data b ext τ ((painted τ J G).side b).toFinset (x.family τ b) :=
    ⟨access b,(now b).2.2,(now b).1.region,valid,gds,post.pins,(now b).1.apart⟩
  exact ⟨loc,⟨inv⟩,⟨input,post.lanes,cuts,by rw [Bool.not_not];exact surf,by rw [Bool.not_not];exact sg⟩⟩

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
