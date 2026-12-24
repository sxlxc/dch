module
public import DCH.Unified.Merger.PhysMergerFinal.Inward.Input
public import DCH.Unified.Merger.PhysMergerFinal.Inward.Walk
import Mathlib.Tactic

/-! Merge directed upper edges in increasing scan order. Each nonterminal
comparison removes one vertex from the interval still to be searched. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Inward
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay
open TieBookWrapper (Heap)
open TwoPhaseEngine TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open scoped Classical

variable {s t u : State} {f : Heap} {q p r : Exact.Query}
  {east pick more : Bool} {τ : Params}

open Set

variable {S T : Finset Point} {xs ys : List Loc} {x y : ℝ} {g : Gate}
  {loc out : Point → Loc} {a b c d : Point}

def count (east : Bool) (S T : Finset Point) (x y : ℝ) :=
  (between east S x y).card + (between east T x y).card + 1

private theorem drop (lt : axis east x < axis east y) (S : Finset Point) (z : ℝ) :
    (between east S y z).card ≤ (between east S x z).card := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨m,h,k⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨m,lt.trans h,k⟩

structure Lanes (f : Heap) (east : Bool) (τ : Params) (xs ys : List Loc)
    (S T : Finset Point) (loc out : Point → Loc) : Prop where
  signs : Signs τ xs ys
  top : ∀ v ∈ xs, TaggedPointRow f v.cache v.point
  bottom : ∀ v ∈ ys, TaggedPointRow f v.cache v.point
  opp : Opposite S T T
  first : Road true f east τ xs S loc
  second : Road false f east τ ys T out

theorem Lanes.ready (m : Lanes f east τ xs ys S T loc out)
    (ab : Arc east S a b) (cd : Arc east T c d) :
    (Exact.Query.mk (loc a) (loc b) (out c) (out d)).ready f :=
  ⟨m.top _ (m.first.mem _ ab.points.1),m.top _ (m.first.mem _ ab.points.2.1),
    m.bottom _ (m.second.mem _ cd.points.1),m.bottom _ (m.second.mem _ cd.points.2.1)⟩

theorem Lanes.separate (m : Lanes f east τ xs ys S T loc out)
    (mb : b ∈ upperVertices S) (md : d ∈ upperVertices T) :
    axis east b.1 ≠ axis east d.1 := by
  intro same
  have eq : b.1 = d.1 := by cases east <;> simpa [axis] using same
  have l := upperVertices_subset _ mb
  have r := upperVertices_subset _ md
  have bd := m.opp.1.columns (Finset.mem_union_left _ l) (Finset.mem_union_right _ r) eq
  exact Finset.disjoint_left.mp m.opp.2.1 l (bd ▸ r)

def Before (east : Bool) (S T : Finset Point) (x y : ℝ) :=
  ∀ z ∈ Ioo (axis east x) (axis east y), roofAt east T z < roofAt east S z

def Covers (g : Gate) (east : Bool) (y : ℝ) (τ : Params) (xs ys : List Loc) :=
  ∀ a ∈ xs, ∀ b ∈ ys, g.flag = .nil → g.first = .ptr a.cache → g.second = .ptr b.cache →
    axis east y ≤ col east τ a ∧ axis east y ≤ col east τ b

theorem Lanes.travel (m : Lanes f east τ xs ys S T loc out)
    (left : Starts east S x a b) (right : Starts east T x c d)
    (span : InnerSpan (UpperChain S) y) (span' : InnerSpan (UpperChain T) y)
    (xy : axis east x < axis east y) (above : Before east S T x y)
    (cover : Covers g east y τ xs ys) {P : State → Prop}
    (finish : ∀ l r u v, Ends east S y l r → Ends east T y u v →
      ∃ ans, Path f east g ⟨loc l,loc r,out u,out v⟩ ans 1 ∧ ∀ t, Output t ans → P t) :
    ∃ n ans, n ≤ count east S T x y ∧ Path f east g ⟨loc a,loc b,out c,out d⟩ ans n ∧
      ∀ t, Output t ans → P t := by
  generalize len : count east S T x y = size
  induction size using Nat.strong_induction_on generalizing x a b c d with
  | h size ih =>
    subst size
    have ab := m.first.segment left.1
    have cd := m.second.segment right.1
    have rows := m.ready left.1 right.1
    have choose := nearer (a:=loc a) (c:=out c) east (m.signs.ends _ ab.right _ cd.right)
    have eb : col east τ (loc b) = axis east b.1 := by rw [col,m.first.eval _ left.1.points.2.1]
    have ed : col east τ (out d) = axis east d.1 := by rw [col,m.second.eval _ right.1.points.2.1]
    have ea : col east τ (loc a) = axis east a.1 := by rw [col,m.first.eval _ left.1.points.1]
    have ec : col east τ (out c) = axis east c.1 := by rw [col,m.second.eval _ right.1.points.1]
    rw [eb,ed] at choose
    by_cases last : axis east y ≤ axis east b.1 ∧ axis east y ≤ axis east d.1
    · obtain ⟨ans,path,ok⟩ := finish a b c d ⟨left.1,left.2.1.trans_lt xy,last.1⟩
        ⟨right.1,right.2.1.trans_lt xy,last.2⟩
      exact ⟨1,ans,by unfold count;omega,path,ok⟩
    have safe : ¬ g.stops ⟨loc a,loc b,out c,out d⟩ := by
      intro h
      have bad := cover _ ab.right _ cd.right h.1 h.2.1 h.2.2
      rw [eb,ed] at bad
      exact last bad
    rcases lt_or_gt_of_ne (m.separate left.1.points.2.1 right.1.points.2.1) with bd | db
    · have by_ : axis east b.1 < axis east y :=
        lt_of_not_ge fun le => last ⟨le,le.trans bd.le⟩
      obtain ⟨e,h⟩ := next_arc left.1.points.2.1 by_ span
      have dec : count east S T b.1 y < count east S T x y := by
        have := fewer left.1.points.2.1 left.2.2 by_
        have := drop left.2.2 T y
        unfold count;omega
      obtain ⟨n,ans,le,path,ok⟩ := ih _ dec (x:=b.1) (a:=b) (b:=e) (c:=c) (d:=d)
        ⟨h,le_rfl,h.points.2.2⟩ ⟨right.1,right.2.1.trans left.2.2.le,bd⟩ by_
        (fun z hz => above _ ⟨left.2.2.trans hz.1,hz.2⟩) rfl
      have sign := first_above ab.width cd.width (m.signs.first _ ab.right _ cd.left _ cd.right)
      have pos := above _ ⟨left.2.2,by_⟩
      rw [ab.onEdge _ ⟨ab.width.le,le_rfl⟩,cd.onEdge _ ⟨by rw [ec,eb];exact right.2.1.trans left.2.2.le,
        by rw [ed,eb];exact bd.le⟩,eb] at sign
      exact ⟨n+1,ans,by omega,.step safe rows
        (.step true (choose.mpr bd.le) (sign.mpr pos.le) (m.first.step _ _ h)) path,ok⟩
    have dy : axis east d.1 < axis east y :=
      lt_of_not_ge fun le => last ⟨le.trans db.le,le⟩
    obtain ⟨e,h⟩ := next_arc right.1.points.2.1 dy span'
    have dec : count east S T d.1 y < count east S T x y := by
      have := fewer right.1.points.2.1 right.2.2 dy
      have := drop right.2.2 S y
      unfold count;omega
    obtain ⟨n,ans,le,path,ok⟩ := ih _ dec (x:=d.1) (a:=a) (b:=b) (c:=d) (d:=e)
      ⟨left.1,left.2.1.trans right.2.2.le,db⟩ ⟨h,le_rfl,h.points.2.2⟩ dy
      (fun z hz => above _ ⟨right.2.2.trans hz.1,hz.2⟩) rfl
    have sign := second_above ab.width cd.width (m.signs.second _ cd.right _ ab.left _ ab.right)
    have pos := above _ ⟨right.2.2,dy⟩
    rw [cd.onEdge _ ⟨cd.width.le,le_rfl⟩,ab.onEdge _ ⟨by rw [ea,ed];exact left.2.1.trans right.2.2.le,
      by rw [eb,ed];exact db.le⟩,ed] at sign
    exact ⟨n+1,ans,by omega,.step safe rows
      (.step false (Bool.eq_false_iff.mpr (mt choose.mp db.not_ge))
        (sign.mpr pos.le) (m.second.step _ _ h)) path,ok⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Inward
