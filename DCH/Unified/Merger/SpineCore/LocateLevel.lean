module
public import DCH.Unified.Merger.SpineCore.GuardStable
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

open ArchivePath (State)
open Extract Init
open DisjointCoreFront (Anchors packet)
open Init.Cross (Model Stu)
open Overlay Historical
variable {τ : Params} {I J A : Inputs} {x : Data} {b flip : Bool}
  {D : DCH.JoinDelete.Physical.Directory} {s t : State} {base g h f : Heap} {root k : ℕ}
  {tab : IncidentTable} {c : Columns} {u : Name} {K G : Finset Point} {p : Point}
  {xs : List Point} {a : Anchors} {lo hi : Loc} {view : SpliceView}
  {pre post : List SiteData} {rows : List (Bool × SiteData)}

namespace Seek

theorem nested (legal : I.Legal) (K : Finset Point) :
    ∀ᶠ t in levels, let A := painted t I K
      ∃ l r, Rim.Nested A.left.toFinset A.right.toFinset l r := by
  filter_upwards [supported I.points] with t sup
  obtain ⟨hs,C,hc⟩ := sup
  unfold painted
  rw [PosState.painted_eq I K hc]
  obtain ⟨l,r,w⟩ := History.wings K legal hs (Finset.Subset.refl _) C
  exact ⟨l,r,w.toNested⟩

def Witness (τ : Params) (I J : Inputs) (K G : Finset Point) (b flip : Bool)
    (p : Point) (xs : List Point) (x : Data) (a : Anchors) (lo hi : Loc) (h : Heap)
    (rows : List (Bool × SiteData)) :=
  ∃ view : SpliceView, view.old = TieBookWrapper.winner τ I K p ∧
    view.fresh = (packet flip b xs).map (TaggedPoint.eval τ) ∧
    ∃ (w : History.GuardAt τ I J K G b x a lo hi view) (c : Columns),
      Geometry τ (painted τ I K) x h c ∧
      Nonempty (FringeInput w.faces.part w.pair.back view (lo.eval τ) (hi.eval τ)
        ((painted τ J G).side b).toFinset) ∧ Slab x b c w rows

def Located (s : State) (x : Data) (h f : Heap) (root : ℕ) (pivot : Loc)
    (rows : List (Bool × SiteData)) :=
  ∃ t k l r, locateAndExtractSlabRoutine.Runs s t C_locate s.size ∧
    Split t.heap k f ∧ addresses x = l ++ (ids rows ++ r) ∧
    Unlinked x root h k l (ids rows) r ∧ Saved t h root l (ids rows) r ∧
    NoStale x (ids rows) pivot

theorem at_level_view (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (hdr : h.lookup root = some (headerRow x)) (near : DisjointCoreFront.Neighbors x b a lo hi)
    (plain : Decoded h lo a.pivot hi) (m : Model τ (painted τ I K) I x c) (cert : Certificate τ (painted τ I K) x) (ok : Compare.Uniform x τ)
    (same : (painted τ I K).side (!b) = (painted τ J G).side (!b))
    (geo : Geometry τ (painted τ I K) x h c)
    (old : view.old = TieBookWrapper.winner τ I K p)
    (fresh : view.fresh = (packet flip b xs).map (TaggedPoint.eval τ))
    (win : History.GuardAt τ I J K G b x a lo hi view)
    (visible : view.old ∈ upperVertices (((painted τ J G).side (!b)).toFinset ∪
      ((painted τ I K).side b).toFinset : Finset Point))
    (sp : Split s.heap h f) (ptr : s.reg 2 = .ptr a.pivot.addr) (top : s.reg 31 = .ptr root) :
    ∃ rows, Witness τ I J K G b flip p xs x a lo hi h rows ∧
      Located s x h f root a.pivot rows := by
  obtain ⟨w,sharp⟩ := refine_guards win
  obtain ⟨l,r,lane⟩ := near.span
  have adj : DisjointCoreCreate.Bridge.Consecutive (x.lane b) lo a.pivot := ⟨l,hi::r,lane⟩
  have oldLink := adj.eval ((m.cert.directions b).source.trans (m.pad.legal.side_canonical b))
  have pivot := (Cross.same_edge oldLink (w.facts.valid.old_left_link w.facts.west) (.inl rfl)).2
  obtain ⟨rows,slab,safe⟩ := clean_slab ov geo same w pivot visible
  obtain ⟨pre,post,cut⟩ := slab.contiguous
  obtain ⟨t,k,run,part,log,save⟩ := execute live ov hdr geo m ok
    (congrArg List.toFinset same.symm) rfl near plain pivot visible sharp slab cut sp ptr top
  exact ⟨rows,⟨view,old,fresh,w,c,geo,w.fringe_iff.mpr (w.spaced_of_core cert same),slab⟩,
    t,k,_,_,run,part,by simp only [addresses,cut,List.map_append,ids],log,save,no_stale safe⟩
theorem at_level (live : LiveGraph x root base g tab) (ov : SpineOverlay x g h)
    (hdr : h.lookup root = some (headerRow x)) (near : DisjointCoreFront.Neighbors x b a lo hi)
    (m : Model τ (painted τ I K) I x c) (cert : Certificate τ (painted τ I K) x) (ok : Compare.Uniform x τ)
    (same : (painted τ I K).side (!b) = (painted τ J G).side (!b))
    (geo : Geometry τ (painted τ I K) x h c)
    (old : view.old = TieBookWrapper.winner τ I K p)
    (fresh : view.fresh = (packet flip b xs).map (TaggedPoint.eval τ))
    (win : History.GuardAt τ I J K G b x a lo hi view)
    (visible : view.old ∈ upperVertices (((painted τ J G).side (!b)).toFinset ∪
      ((painted τ I K).side b).toFinset : Finset Point))
    (sp : Split s.heap h f) (ptr : s.reg 2 = .ptr a.pivot.addr) (top : s.reg 31 = .ptr root) :
    ∃ rows, Witness τ I J K G b flip p xs x a lo hi h rows ∧
      Located s x h f root a.pivot rows :=
  at_level_view live.view ov hdr near (decoded_of_live live ov near) m cert ok same geo old fresh win visible sp ptr top

end Seek

end DCH.Unified.Merger.SpineCore
