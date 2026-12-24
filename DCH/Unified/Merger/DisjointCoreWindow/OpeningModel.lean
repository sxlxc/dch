module
public import DCH.Unified.Merger.DisjointCoreWindow.OpeningBands
public import DCH.Unified.Merger.DisjointCoreWindow.GuardedEdit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.History
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

open Overlay Historical Filter CutList DisjointCoreTwoPhase
variable {s v q : Store R_win 10} {x data : Data} {f : Heap} {zs : List SiteData}
  {r : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc}

def Present (τ : Params) (I J : Inputs) (K G : Finset Point) (b flip : Bool)
    (p : Point) (xs : List Point) (x : Data) (a : Anchors) (lo hi : Loc) :=
  (painted τ I K).side (!b) = (painted τ J G).side (!b) ∧
  ∃ view : SpliceView, view.old = TieBookWrapper.winner τ I K p ∧
    view.fresh = (packet flip b xs).map (TaggedPoint.eval τ) ∧
    ∃ w : GuardAt τ I J K G b x a lo hi view,
      Nonempty (FringeInput w.faces.part w.pair.back view (lo.eval τ) (hi.eval τ)
        ((painted τ J G).side b).toFinset) ∧
      1 ≤ w.faces.part.live.bands.length ∧ w.faces.part.live.bands.length ≤ 24 ∧
      ∃ pre live post, plain x (!b) = pre ++ (live ++ post) ∧
        List.Forall₂ (Corresponds τ) (Exchange.inside w.faces.part.live) live ∧
        live.length + reverseCount w.faces.part.live.bands = w.faces.part.live.bands.length

theorem present (out : GuardedEdit r I J K G b flip p xs u u' f x data a lo hi zs v q s) :
    ∀ᶠ τ in levels, Present τ I J K G b flip p xs x a lo hi := by
  obtain ⟨_,logic⟩ := out.edit.edit.history.1
  filter_upwards [out.guards,logic.cert] with τ guard cert
  obtain ⟨same,view,old,fresh,⟨w⟩⟩ := guard
  obtain ⟨pre,live,post,eq,_,rows,_⟩ := w.live_rows
  exact ⟨same,view,old,fresh,w,w.fringe_iff.mpr (w.spaced_of_core cert same),w.size.1,w.size.2,
    pre,live,post,eq,rows,by rw [← rows.length_eq,← band_count]⟩

end DCH.Unified.Merger.DisjointCoreWindow.History
