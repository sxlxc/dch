module

public import DCH.Hull.ChartSlotWireCacheAfter
public import DCH.Hull.ChartSlotVerticalRoute
import Mathlib.Tactic

/-! For a freshly joined singleton, the first Replace operand is exactly the lower merger's published handle. Comparison against the two distinct child headers selects the singleton's true side. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

open Merger.Physical.SharedHandle.Alignment (locate)
variable {S T : Finset Point} {l r child leaf root dir : ℕ} {p : Point}

def Solo (H : Rows 9) (d : JoinDelete.Physical.Directory) (A B : List Vertex)
    (l r : ℕ) (p : Point) (side : Bool) :=
  l≠r ∧ ∀k z,z∈pair A B k → z.point=p →
    k=side ∧ Vertical H (d.base p) (if k then r else l) z.addr 0

theorem Mounted.solo (q : Mounted H K d S T A B l r child leaf root)
    (source : Solo H d A B l r p side) (hx : x∈q.fork.upper) (point : x.point=p) :
    Vertical K (d.base p) root x.addr 2 ∧
    Descent.Target K x.addr q.fork.childDir (locate q.fork.lowerCache.entries p) side := by
  obtain ⟨top,_,y,hy,pt,edge⟩ := (q.high _ hx).1
  cases top with
  | true => cases hy
  | false =>
    change y∈q.fork.lower at hy
    obtain ⟨choice,_,z,hz,zp,link⟩ := (q.low _ hy).1
    have yp := pt.trans point
    obtain ⟨rfl,base⟩ := source.2 _ _ hz (zp.trans yp)
    have old := (Above.extend q.extends_).path base
    have low (x) (hx : x∈q.fork.lower) := (q.low x hx).2
    have high (x) (hx : x∈q.fork.upper) := (q.high x hx).2
    have first := current q.parent.level.cells high hx
    have middle := current q.lowerLevel.level.cells low hy
    rw [(q.fork.upperHull.handles _ hx).trans (congrArg d.base point)] at first
    rw [(q.fork.lowerHull.handles _ hy).trans (congrArg d.base yp)] at middle
    have head := ancestor q.parent high hx
    have below := ancestor q.lowerLevel low hy
    have published := q.location_low hy
    have tag := published.handleAt
    rw [yp] at tag
    have via : ∀k : Bool, word K child (if k then 4 else 3)=some (.ptr (if k then r else l)) := by
      intro k;cases k <;> exact Option.map_eq_some_iff.mpr ⟨_,q.lowerLevel.data,rfl⟩
    refine ⟨.push first head edge ((q.location_high hx).portal false
      (Option.map_eq_some_iff.mpr ⟨_,q.parent.data,rfl⟩))
        (.push middle below link (published.portal choice (via choice)) old),
      ⟨_,_,_,_,_,edge,link,middle,old.origin.1,below,tag,published.directory,?_⟩⟩
    intro candidate h
    have eq := Word.ptr.inj (Option.some.inj ((via candidate).symm.trans h))
    have ne := source.1
    cases candidate <;> cases choice <;> simp_all

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
