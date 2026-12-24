module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Sides
import Mathlib.Tactic

/-! From a classified stationary site and its actual surviving payload,
recover exactly one ordered refinement job or one wholly reversed interval. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)
open Launch (oldInner oldOuter edited family End Scanned)
open CutList
open CertRefine.Seed (Contains)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z y : SiteData}
  {back : Bool} {s v : State} {τ : Params} {i : Fin 24} {n k : ℕ}
  {pre post : List SiteData}


open Launch (StampedAt Trail)
open ContactBand (Left Right Change)
open Refine (Job Straddles)
open OracleArray Set

variable {a : Enclosed w t} {g g' : Heap} {x : SiteData}
  {l r : End w τ} {c d : Current w τ}
  {e : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)}

variable {o : Option SiteData}

def Keys (w : Work root I J K G u b flip p xs h f src out) :=
  ∀ z ∈ stream false w.hist, z.keys = Candidate.keys z.inner

theorem Interval.changes (arc : Interval a τ z l r) :
    Nonempty (Change w τ l) ∧ Nonempty (Change w τ r) := by
  let D := UpperChain (discretize (edited w τ) (family w τ))
  have get (i : End w τ) (range : i.point.1 ∈ Icc l.point.1 r.point.1) : Nonempty (Change w τ i) := by
    obtain ⟨u,_⟩ := Updated.fresh i (storedColumns D rfl) arc.geo.roofSite range
      (storedColumns_valid _ rfl _) arc.shrink
    exact ⟨u⟩
  exact ⟨get l ⟨le_rfl,arc.old.1.le⟩,get r ⟨arc.old.1.le,le_rfl⟩⟩

theorem Fate.pack (g : Heap) (fate : Fate w z o) (mem : z ∈ stream false w.hist)
    (payload : ∀ y ∈ o, StampedAt a g' y)
    (keys : ∀ y ∈ o, y.keys = Candidate.keys y.inner) :
    ∀ᶠ τ in levels, ∀ l r : End w τ, z.lo.matches τ false l → z.hi.matches τ true r →
      ∀ curr, o.toList.Forall₂ (Next a g τ) curr → Packed a g τ z l.point.1 r.point.1 curr := by
  cases fate with
  | same low high =>
    filter_upwards [interval a mem,low.current (a:=a) (g:=g),high.current (a:=a) (g:=g)]
      with τ scope west east
    intro l r lo hi curr edits
    cases edits with
    | @cons _ x _ _ edit rest =>
      cases rest
      have side := polarity (payload _ rfl)
      obtain ⟨c,left,one⟩ := west _ _ side rfl edit l lo
      obtain ⟨d,right,two⟩ := east _ _ side rfl edit r hi
      exact packed_same (scope l r lo hi) mem low high (edit.payload side)
        (by rw [edit.keys,edit.inner];exact keys _ rfl) edit.inner left right one two
  | retired lost =>
    filter_upwards [lost] with τ gone
    intro l r lo hi curr edits
    cases edits
    have rev := (gone l r lo hi).reversed
    refine ⟨.reverse none (.cut l.point.1) (.cut r.point.1),rfl,⟨mem,_,_,lost⟩,trivial,rfl,rfl,
      rev.width,rev.strict _ ⟨le_rfl,rev.width.le⟩,rev.strict _ ⟨rev.width.le,le_rfl⟩,?_⟩
    exact fun _ h => rev.strict _ (Ioo_subset_Icc_self h)
  | @single y back s n near far done _ =>
    filter_upwards [interval a mem,far.current (a:=a) (g:=g),done.strict mem near]
      with τ scope other found
    intro l r lo hi curr edits
    cases edits with
    | @cons _ x _ _ edit rest =>
      cases rest
      have arc := scope l r lo hi
      obtain ⟨⟨u⟩,⟨v⟩⟩ := arc.changes
      obtain ⟨e,new_,inside,shift⟩ := found l r lo hi
      have side := polarity (payload _ rfl)
      have canonical : x.keys = Candidate.keys x.inner := by
        rw [edit.keys,edit.inner];exact keys _ rfl
      have fixed := edit.keep side new_
      have fresh := other y x side done.other edit
      cases back
      · obtain ⟨d,right,two⟩ := fresh r hi
        exact packed_low arc mem near far (edit.payload side) canonical edit.inner fixed right two inside (shift u v)
      obtain ⟨c,left,one⟩ := fresh l lo
      exact packed_high arc mem far near (edit.payload side) canonical edit.inner left fixed one inside (shift u v)
  | @both mid y s v n m low high done =>
    filter_upwards [interval a mem,done.shifted mem low high] with τ scope found
    intro l r lo hi curr edits
    cases edits with
    | @cons _ x _ _ edit rest =>
      cases rest
      have arc := scope l r lo hi
      obtain ⟨⟨u⟩,⟨v⟩⟩ := arc.changes
      obtain ⟨e,d,left,right,shift⟩ := found l r lo hi
      have side := polarity (payload _ rfl)
      have canonical : x.keys = Candidate.keys x.inner := by
        rw [edit.keys,edit.inner];exact keys _ rfl
      exact packed_both arc mem low high (edit.payload side) canonical edit.inner
        (edit.keep (back:=false) side left) (edit.keep (back:=true) side right) (shift u v)

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
