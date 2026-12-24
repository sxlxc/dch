module

public import DCH.Hull.ChartSlotSoloInput
import Mathlib.Tactic

/-! The two-level join supplies every physical precondition of the native singleton edit on the post-cut heap. Both the private source table and the real child are derived from the same join receipt. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

namespace Join
open Wire (Mounted)
variable {d : JoinDelete.Physical.Directory} {S T : Finset Point} {A B : List Cell}
  {l r child leaf root : ℕ} {side : Bool} {a : Descent.Machine}
  {fork : Mounted H K d S T A B l r child leaf root}
  (issued : Wire.Issued fork x p side J a)
  (outside : p∉(if side then S else T))

structure Children (H : Rows 9) (d : JoinDelete.Physical.Directory)
    (S T : Finset Point) (l r : ℕ) (A B : List Cell) : Prop where
  left : JoinDelete.Physical.JoinVisibility.HullList d H S A
  right : JoinDelete.Physical.JoinVisibility.HullList d H T B
  lhs : Thread H l A
  rhs : Thread H r B

theorem peer (src : Children H d S T l r A B) (side : Bool) :
    JoinDelete.Physical.JoinVisibility.HullList d H (if side then S else T) (Wire.pair A B (!side)) ∧
    Thread H (if side then l else r) (Wire.pair A B (!side)) := by
  cases side
  · exact ⟨src.right,src.rhs⟩
  · exact ⟨src.left,src.lhs⟩

theorem facing (src : Children H d S T l r A B)
    (single : (if side then T else S)={p}) (hy : y∈fork.fork.lower) (ne : y.point≠p) :
    ∃z∈Wire.pair A B (!side),z.point=y.point ∧ FingerTree.Code.read K y.addr 5=some (.ptr z.addr) := by
  obtain ⟨k,_,z,hz,pt,edge⟩ := (fork.low _ hy).1
  have diff : k≠side := by
    intro eq
    subst k
    have pts : (Wire.pair A B side).map Cell.point=UpperChain (if side then T else S) := by
      cases side
      · exact src.left.points
      · exact src.right.points
    rw [single,Kinetic.BlockState.singleton_chain] at pts
    have mem := List.mem_map_of_mem (f:=Cell.point) hz
    rw [pts,pt] at mem;exact ne (List.mem_singleton.mp mem)
  rw [←(show ∀a b : Bool,a≠b → a=(!b) by decide) _ _ diff]
  exact ⟨z,hz,pt,edge⟩

theorem supplied (issued : Wire.Issued fork x p side J a)
    (outside : p∉(if side then S else T)) (src : Children H d S T l r A B)
    (single : (if side then T else S)={p}) (hx : x∈fork.fork.upper) (pt : x.point=p) :
    ∃slot,a.reg 3=.ptr slot ∧ a.reg 4=.ptr child ∧
      Nonempty (Entry (model issued outside) d J child slot) := by
  obtain ⟨y,hy,point,slot,top⟩ := chosen issued hx pt
  obtain ⟨L,R,split_⟩ := List.append_of_mem hy
  obtain ⟨u,sent⟩ := issued.old
  obtain ⟨hull,thread⟩ := peer src side
  have entry := thread_after sent (thread.extend fork.extends_) (.inr (Wire.other_source hull outside))
  have lower_ := thread_after sent fork.lowerLevel.level
    (.inl ⟨fork.fork.childDir,Option.map_eq_some_iff.mpr ⟨_,fork.lowerLevel.data,rfl⟩⟩)
  refine ⟨y.addr,slot,top,⟨_,_,entry,hull.points,hull.handles,?_,L,R,y,rfl,point,?_,?_,?_,?_⟩⟩
  · have anc := Wire.ancestor fork.lowerLevel (fun z h => (fork.low z h).2) hy
    change FingerTree.Code.read J child (otherField side)=_
    rw [sent.edge anc (by cases side <;> decide)]
    cases side <;> exact Option.map_eq_some_iff.mpr ⟨_,fork.lowerLevel.data,rfl⟩
  · rw [←split_];exact lower_
  · rw [←split_,prior];exact fork.fork.lowerHull.points
  · intro z hz
    rw [←split_] at hz
    rw [sent.fixed (by decide)]
    exact (fork.location_low hz).handleAt
  · intro z hz
    have mem : z∈fork.fork.lower := by
      rw [split_]
      exact (List.mem_append.mp hz).elim (List.mem_append_left _)
        (fun h => List.mem_append_right _ (.tail _ h))
    obtain ⟨v,hv,same,edge⟩ := facing src single mem (point_neq split_ point z hz)
    exact ⟨v,hv,same,(sent.fixed (by decide)).trans edge⟩

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
