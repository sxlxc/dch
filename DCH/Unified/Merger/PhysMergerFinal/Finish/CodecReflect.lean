module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecCoverage
import Mathlib.Tactic

/-! The two endpoints of every ordinary certificate remain at the same columns through a deep edit. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open Set Overlay Historical Exchange
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {left right : Point} {view : SpliceView} {own : SpliceView.AnchorOwners view}
  {ss us : List SiteData} {k : Shortcut}
  {q a b : Point} {z : SiteData}



def LiftsAt (τ : Params) (S V U T : Finset Point) (H : Finset Shortcut) :=
  ∀ (p : SiteEnd S V H) {e : BoundRec} {d : Bool}, e.matches τ d p →
    ∃ q : SiteEnd U T H, q.point = p.point ∧ e.matches τ d q
namespace Cover
variable (m : Cover S V T H L view left right)
include m


theorem lifting : LiftsAt τ S V S T H :=
  fun p _ _ bound => ⟨m.site p,m.point p,m.matching bound⟩

theorem reverse_lifting : LiftsAt τ V S T S L := by
  intro p e d bound
  have away : p.point.1 < left.1 ∨ right.1 < p.point.1 := by
    cases p with
    | selected c => exact m.clear c
    | equality e => exact m.reverse_far e
  let w := m.wing (eastward (right:=right) p.point.1)
  have off := before away
  have same := (w.same_end p off).point.symm
  exact ⟨w.endpoint p off,same,Border.wing_bound w off same bound⟩

end Cover

private theorem paired {α : Type} {R : α → SiteData → Prop} {xs : List α} {ss : List SiteData}
    (rel : List.Forall₂ R xs ss) (mem : z ∈ ss) : ∃ y, R y z := by
  induction rel with
  | nil => cases mem
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨_,h⟩
    exact ih m

theorem LiftsAt.reflect {U : Finset Point} {C : Columns} (lift : LiftsAt τ S V U T H)
    (src : History.Pair τ S V H L ss us)
    (gp : GeneralPosition (U ∪ T : Finset Point)) (dis : Disjoint U T)
    (old : Reflects τ S V H ss C) : Reflects τ U T H ss C := by
  intro z mz p q left right
  obtain ⟨_,m⟩ := paired src.ordinary mz
  obtain ⟨low,high⟩ := old z mz _ _ m.low m.high
  obtain ⟨_,lo,ml⟩ := lift _ m.low
  obtain ⟨_,hi,mh⟩ := lift _ m.high
  rw [low,high,←lo,←hi]
  exact ⟨SpineCore.Init.Axis.unique gp dis ml left,SpineCore.Init.Axis.unique gp dis mh right⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
