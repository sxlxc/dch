module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Carry
public import DCH.Unified.Merger.PhysMergerFinal.Finish.StageBridge
import Mathlib.Tactic

/-! Preserve the chord invariant through an executed renewal. The two
owner probes yield a list of length at most one, whose inclusion in the
retired slice suffices independently of the marker configuration. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}


open DCH.JoinDelete.Physical (Directory)
open DisjointCoreBack
variable {y : Data} {d : Directory} {k : ℕ} {u' : Name} {a : Plan} {win : SpineBack.Window}
  {west right : Tip.Register}

def slabAt (a : Plan) (side : Bool) := if side then a.right else a.left

theorem restore_chords
    (ready : StrongReady chorded d root I K u k h) (edit : PerturbedEdit I K b p xs J G flip)
    (seen : Tip.Seen w west right) (retire : Tip.picked west right ⊆ (slabAt a b).old)
    (src : ∀ side, (y.lane side).map Loc.point = source J G side)
    (splice : ∀ side, Carries w side (slabAt a side) y) :
    ∀ side, Chords y side := by
  intro side
  exact (splice side).chords edit (all_chords w ready side) (src side) seen
    (by rintro rfl;exact retire)

theorem after_retirement
    (ready : StrongReady chorded d root I K u k h) (edit : PerturbedEdit I K b p xs J G flip)
    (seen : Tip.Seen w west right) (retire : Tip.picked west right ⊆ (slabAt a b).old)
    (index : Catalog a y J G u') (colors : Guarded y J G)
    (splice : ∀ side, Carries w side (slabAt a side) y) :
    Tests w.x y I J K G ∧ chorded.holds y J G := by
  have all := restore_chords ready edit seen retire index.src splice
  refine ⟨?_,colors,all⟩
  intro side c mc missing
  exact (missing (by rw [←index.src];exact all side c mc)).elim

theorem CheckedRows.chorded
    (cursor : CheckedWindow d w u' a win)
    (ready : StrongReady Finish.chorded d root I K u k h) (edit : PerturbedEdit I K b p xs J G flip)
    (seen : Tip.Seen w west right) (retire : Tip.picked west right ⊆ (slabAt a b).old)
    (splice : ∀ y base core tab, Repair d I J K G p u u' a y base →
      SpineBack.Transfer b w.x y tab win I J K G h w.ext a.frame a.frame (win.clean core) →
      (∀ᶠ τ in levels, DisjointCoreBack.Renewal a w.x y (painted τ I K) (painted τ J G) τ) →
      ∀ side, Carries w side (slabAt a side) y)
    (mask : ∀ y base core tab, Repair d I J K G p u u' a y base →
      SpineBack.Transfer b w.x y tab win I J K G h w.ext a.frame a.frame (win.clean core) →
      (∀ᶠ τ in levels, DisjointCoreBack.Renewal a w.x y (painted τ I K) (painted τ J G) τ) →
      MaskData w y (fun _ => False)) :
    CheckedRows Finish.chorded d w u' a win := by
  intro y base core tab rep join renew
  obtain ⟨tests,ok⟩ := after_retirement ready edit seen retire rep.index (guarded_of_fresh (fresh_of_repair rep))
    (splice y base core tab rep join renew)
  exact ⟨mask y base core tab rep join renew,tests,ok,cursor y base core tab rep join renew⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
