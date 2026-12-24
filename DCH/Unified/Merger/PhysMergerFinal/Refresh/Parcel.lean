module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Interval
import Mathlib.Tactic

/-! One archive cell contributes either a reversed fragment, possibly
without a physical row, or a probe with zero, one or two reversed end pieces. -/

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

open Second (Fragments BySite)
variable {S V T : Finset Point} {H : Finset Shortcut}
  {W : EdgeWindows S (discretize T H)} {l₀ r₀ : ℝ}

inductive Parcel (S T : Finset Point) (H : Finset Shortcut)
  | reverse (row : Option SiteData) (lo hi : ReverseEnd S T H)
  | probe (j : Job S T H) (west east : List (SiteBand S T H))

namespace Parcel

def rows : Parcel S T H → List SiteData
  | .reverse row .. => row.toList
  | .probe j .. => [j.z]

def jobs : Parcel S T H → List (Job S T H)
  | .reverse .. => []
  | .probe j .. => [j]

def isReverse : SiteBand S T H → Bool
  | .reversed .. => true
  | _ => false

def Fits (l r : ℝ) : Parcel S T H → Prop
  | .reverse _ a b => a.column = l ∧ b.column = r ∧ a.column < b.column ∧
      (SiteBand.reversed a b).Sound (discretize T H)
  | .probe j west east =>
    j.a.Ordered j.d ∧ west.length ≤ 1 ∧ east.length ≤ 1 ∧
    (west ++ east).all isReverse = true ∧
      ∀ W : EdgeWindows S (discretize T H),
        Fragments W l j.a.point.1 west [] west.length ∧
        Fragments W j.d.point.1 r east [] east.length

def Live (a : Enclosed w t) (g : Heap) (τ : Params) :
    Parcel (oldInner w τ) (edited w τ) (family w τ) → Prop
  | .reverse none .. => True
  | .reverse (some z) .. => z ∈ stream true w.hist ∧ z.owner = none ∧ ClosedSite w.x g z
  | .probe j .. => Ready a g τ j

theorem after {j : Job S T H} {west east : List (SiteBand S T H)} {cells es}
    (fit : Fits l₀ r₀ (.probe j west east)) (run : CellTrace W j.a j.d j.state cells es) :
    Fragments W l₀ r₀ (west ++ CellTrace.bands cells ++ east) es
      (west.length + 1 + east.length) := by
  obtain ⟨ord,_,_,_,all⟩ := fit
  obtain ⟨left,right⟩ := all W
  have center : Fragments W j.a.point.1 j.d.point.1 (CellTrace.bands cells) es 1 := by
    simpa only [List.append_nil] using Fragments.normal run ord.1.le (.nil _)
  simpa only [List.nil_append,List.append_nil] using (left.append center).append right

theorem reversed {o : Option SiteData} {e d : ReverseEnd S T H}
    (fit : Fits l₀ r₀ (.reverse o e d)) :
    Fragments W l₀ r₀ [.reversed e d] [] 1 := by
  obtain ⟨rfl,rfl,width,sound⟩ := fit
  exact .reverse _ _ sound width (.nil _)

end Parcel

abbrev Packet (w : Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  Parcel (oldInner w τ) (edited w τ) (family w τ)

/-- Each of the two shifted contacts contributes one reversed end.
The decision is read from the slot of the former site. -/
def Flank (w : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (z : SiteData) (back : Bool) (i : Current w τ)
    (bs : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))) :=
  (Clear w z back ∧ bs = []) ∨
  (w.Decides z back .nil ∧ ∃ e x, i = .equality e ∧
    bs = [if back then .reversed (.equality e) (.cut x) else .reversed (.cut x) (.equality e)])

def Origin (w : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (z : SiteData) : Packet w τ → Prop
  | .reverse (some y) (.cut _) (.cut _) => y = z ∧ z ∈ stream true w.hist ∧ z.inner = []
  | .reverse none (.cut _) (.cut _) =>
    z ∈ stream false w.hist ∧ ∃ back n, Retire.Lost w z back n
  | .probe j west east =>
    z ∈ stream false w.hist ∧ Flank w τ z false j.a west ∧ Flank w τ z true j.d east
  | _ => False

def Packed (a : Enclosed w t) (g : Heap) (τ : Params) (z : SiteData) (l r : ℝ) (rows : List SiteData) :=
  ∃ plan : Packet w τ, plan.rows = rows ∧ Origin w τ z plan ∧ plan.Live a g τ ∧ plan.Fits l r

theorem packed_same (arc : Interval a τ z l r)
    (mem : z ∈ stream false w.hist) (west : Clear w z false) (east : Clear w z true)
    (pay : StampedAt a g x) (keys : x.keys = Candidate.keys x.inner) (inner : x.inner = z.inner)
    (low : x.lo.matches τ false c) (high : x.hi.matches τ true d)
    (left : c.point = l.point) (right : d.point = r.point) :
    Packed a g τ z l.point.1 r.point.1 [x] := by
  obtain ⟨rows,valid,shape⟩ := arc.prior
  rw [←left,←right] at valid
  rw [←inner] at shape
  have ord := Cursor.changed_order arc.shrink arc.old
    (congrArg Prod.fst left.symm) (congrArg Prod.fst right.symm)
  have ready := arc.ready pay keys ord low high (left.symm ▸ arc.left) (right.symm ▸ arc.right)
    (congrArg Prod.fst left.symm).le (congrArg Prod.fst right).le valid shape
  refine ⟨.probe _ [] [],rfl,⟨mem,.inl ⟨west,rfl⟩,.inl ⟨east,rfl⟩⟩,ready,ord,by simp,by simp,rfl,?_⟩
  intro W
  change Fragments _ _ c.point.1 _ _ _ ∧ Fragments _ d.point.1 _ _ _ _
  rw [left,right]
  exact ⟨.nil _,.nil _⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
