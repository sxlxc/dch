module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Parcel
import Mathlib.Tactic

/-! Each installed equality bounds one reversed piece and provides a
strict flank for the next probe. The middle job uses the exact trimmed rows. -/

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

open Second (Fragments)
open ContactBand (Double Shifted piece trim)

variable {u₀ : Change w τ l} {v₀ : Change w τ r}
  {d₀ : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)}

theorem packed_low (arc : Interval a τ z l r)
    (mem : z ∈ stream false w.hist) (west : w.Decides z false .nil)
    (east : Clear w z true)
    (pay : StampedAt a g x) (keys : x.keys = Candidate.keys x.inner) (inner : x.inner = y.inner)
    (low : x.lo.matches τ false (.equality e)) (high : x.hi.matches τ true d)
    (right : d.point = r.point) (inside : e.point.1 ∈ Ioo l.point.1 r.point.1)
    (one : Shifted false u₀.current v₀.current e τ y) :
    Packed a g τ z l.point.1 r.point.1 [x] := by
  obtain ⟨rows,valid,_⟩ := arc.prior
  have prior : SliceRows u₀.current.point v₀.current.point rows := by
    rw [u₀.point,v₀.point];exact valid
  have shape := one.slice prior
  rw [←inner] at shape
  have slice : SliceRows e.point d.point (trim false e rows) := by
    rw [right,←v₀.point]; exact one.hit.trim_rows prior
  have ord : (SiteEnd.equality e).Ordered d :=
    ⟨inside.2.trans_eq (congrArg Prod.fst right.symm),trivial⟩
  have left : Left (oldInner w τ) (edited w τ) e.point := by
    refine .inr ⟨_,inside.1,?_⟩
    intro s hs
    have lt : u₀.current.point.1 < s := by rw [u₀.point]; exact hs.1
    exact arc.raw ⟨hs.1.le,(hs.2.trans inside.2).le⟩ (one.hit.strict _ ⟨lt.le,hs.2⟩)
  have ready := arc.ready pay keys ord low high left (right.symm ▸ arc.right) inside.1.le
    (congrArg Prod.fst right).le slice shape
  refine ⟨.probe _ [piece false u₀.current v₀.current e] [],rfl,⟨mem,.inr ⟨west,_,u₀.current.point.1,rfl,rfl⟩,.inl ⟨east,rfl⟩⟩,ready,ord,le_rfl,by simp,rfl,?_⟩
  intro W
  change Fragments _ _ e.point.1 _ _ _ ∧ Fragments _ d.point.1 _ _ _ _
  rw [right,←u₀.point]
  exact ⟨.reverse (.cut _) (.equality _) one.hit.sound one.hit.range.1 (.nil _),.nil _⟩

theorem packed_high (arc : Interval a τ z l r)
    (mem : z ∈ stream false w.hist) (west : Clear w z false)
    (east : w.Decides z true .nil)
    (pay : StampedAt a g x) (keys : x.keys = Candidate.keys x.inner) (inner : x.inner = y.inner)
    (low : x.lo.matches τ false c) (high : x.hi.matches τ true (.equality e))
    (left : c.point = l.point) (inside : e.point.1 ∈ Ioo l.point.1 r.point.1)
    (one : Shifted true u₀.current v₀.current e τ y) :
    Packed a g τ z l.point.1 r.point.1 [x] := by
  obtain ⟨rows,valid,_⟩ := arc.prior
  have prior : SliceRows u₀.current.point v₀.current.point rows := by
    rw [u₀.point,v₀.point];exact valid
  have shape := one.slice prior
  rw [←inner] at shape
  have slice : SliceRows c.point e.point (trim true e rows) := by
    rw [left,←u₀.point]; exact one.hit.trim_rows prior
  have ord : c.Ordered (.equality e) :=
    ⟨(congrArg Prod.fst left).trans_lt inside.1,by cases c <;> trivial⟩
  have right : Right (oldInner w τ) (edited w τ) e.point := by
    refine .inr ⟨_,inside.2,?_⟩
    intro s hs
    have lt : s < v₀.current.point.1 := by rw [v₀.point]; exact hs.2
    exact arc.raw ⟨(inside.1.trans hs.1).le,hs.2.le⟩ (one.hit.strict _ ⟨hs.1,lt.le⟩)
  have ready := arc.ready pay keys ord low high (left.symm ▸ arc.left) right
    (congrArg Prod.fst left.symm).le inside.2.le slice shape
  refine ⟨.probe _ [] [piece true u₀.current v₀.current e],rfl,⟨mem,.inl ⟨west,rfl⟩,.inr ⟨east,_,v₀.current.point.1,rfl,rfl⟩⟩,ready,ord,by simp,le_rfl,rfl,?_⟩
  intro W
  change Fragments _ _ c.point.1 _ _ _ ∧ Fragments _ e.point.1 _ _ _ _
  rw [left,←v₀.point]
  exact ⟨.nil _,.reverse (.equality _) (.cut _) one.hit.sound one.hit.range.2 (.nil _)⟩

theorem packed_both {mid : SiteData} (arc : Interval a τ z l r)
    (mem : z ∈ stream false w.hist) (west : w.Decides z false .nil)
    (east : w.Decides z true .nil)
    (pay : StampedAt a g x) (keys : x.keys = Candidate.keys x.inner) (inner : x.inner = y.inner)
    (low : x.lo.matches τ false (.equality e)) (high : x.hi.matches τ true (.equality d₀))
    (both : Double u₀.current v₀.current e d₀ τ mid y) :
    Packed a g τ z l.point.1 r.point.1 [x] := by
  obtain ⟨rows,valid,_⟩ := arc.prior
  have prior : SliceRows u₀.current.point v₀.current.point rows := by
    rw [u₀.point,v₀.point];exact valid
  obtain ⟨_,shape,slice⟩ := both.slice prior
  rw [←inner] at shape
  have lo : l.point.1 < e.point.1 := by rw [←u₀.point];exact both.left.hit.range.1
  have hi : d₀.point.1 < r.point.1 := by rw [←v₀.point];exact both.right.hit.range.2
  have left : Left (oldInner w τ) (edited w τ) e.point := by
    refine .inr ⟨_,lo,?_⟩
    intro s hs
    have lt : u₀.current.point.1 < s := by rw [u₀.point];exact hs.1
    exact arc.raw ⟨hs.1.le,(hs.2.trans (both.width.trans hi)).le⟩
      (both.left.hit.strict _ ⟨lt.le,hs.2⟩)
  have right : Right (oldInner w τ) (edited w τ) d₀.point := by
    refine .inr ⟨_,hi,?_⟩
    intro s hs
    have lt : s < v₀.current.point.1 := by rw [v₀.point];exact hs.2
    exact arc.raw ⟨((lo.trans both.width).trans hs.1).le,hs.2.le⟩
      (both.right.hit.strict _ ⟨hs.1,lt.le⟩)
  have ord : (SiteEnd.equality e).Ordered (.equality d₀) := ⟨both.width,trivial⟩
  have ready := arc.ready pay keys ord low high left right lo.le hi.le slice shape
  refine ⟨.probe _ [piece false u₀.current v₀.current e] [piece true u₀.current v₀.current d₀],
    rfl,⟨mem,.inr ⟨west,_,u₀.current.point.1,rfl,rfl⟩,.inr ⟨east,_,v₀.current.point.1,rfl,rfl⟩⟩,ready,ord,le_rfl,le_rfl,rfl,?_⟩
  intro W
  change Fragments _ _ e.point.1 _ _ _ ∧ Fragments _ d₀.point.1 _ _ _ _
  rw [←u₀.point,←v₀.point]
  exact ⟨.reverse (.cut _) (.equality _) both.left.hit.sound both.left.hit.range.1 (.nil _),
    .reverse (.equality _) (.cut _) both.right.hit.sound both.right.hit.range.2 (.nil _)⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
