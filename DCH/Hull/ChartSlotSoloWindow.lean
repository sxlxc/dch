module

public import DCH.Hull.ChartSlotSoloTurn
import Mathlib.Tactic

/-! The loop touches precisely the requested sibling interval, preserving both pending cursors and every preexisting field outside the corresponding visibility marks. -/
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

open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}

structure Marked (q : Model) (H K : Rows 9) (ps : List Point) : Prop where
  live : H.keys⊆K.keys
  handles : ∀p∈ps,q.loc p∈q.es.map Item.addr
  same : ∀i∈H.keys,∀f : Fin 9,(i∉ps.map q.loc ∨ f≠2) →
    FingerTree.Code.read K i f=FingerTree.Code.read H i f
  wrote : ∀p∈ps,FingerTree.Code.read K (q.loc p) 2=some (.ptr (q.loc p))

namespace Marked
variable {xs ys : List Point}

theorem refl (q : Model) (H : Rows 9) : Marked q H H [] :=
  ⟨Finset.Subset.refl _,by simp,fun _ _ _ _ => rfl,by simp⟩

theorem more (a : Marked q H J xs) (b : Marked q J K ys) : Marked q H K (ys++xs) := by
  refine ⟨a.live.trans b.live,fun p hp => (List.mem_append.mp hp).elim
    (b.handles p) (a.handles p),?_,?_⟩
  · intro i hi f off
    rw [List.map_append,List.mem_append,not_or] at off
    exact (b.same i (a.live hi) f (off.imp_left And.left)).trans
      (a.same i hi f (off.imp_left And.right))
  · intro p hp
    by_cases hit : q.loc p∈ys.map q.loc
    · obtain ⟨z,hz,eq⟩ := List.mem_map.mp hit
      rw [←eq];exact b.wrote z hz
    · have mem := (List.mem_append.mp hp).resolve_left
        (fun h => hit (List.mem_map_of_mem h))
      have prior := a.wrote p mem
      exact (b.same _ (Merger.Physical.SharedHandle.Retained.read_live prior) 2 (.inl hit)).trans prior

theorem one (pair : Pair q d H x y w v) (node : ℕ) (out : Word) :
    Marked q H (push H y.base node (q.loc x.point) y.addr out) [x.point] := by
  refine ⟨by rw [push_keys];exact Finset.subset_insert ..,
    by simpa using pair.loc,?_,?_⟩
  · intro i hi f off
    rw [push_old pair.active hi,ite_eq_right]
    intro eq
    exact off.elim (fun miss => miss (by simp [eq.1])) (fun ne => ne eq.2)
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [push_old pair.active pair.active,ite_eq_left ⟨rfl,rfl⟩]

theorem broad (a : Marked q H K ps) : Frame q H K := by
  refine ⟨a.live,?_⟩
  intro i hi f _ ok
  apply a.same _ hi f
  exact ok.imp_left (fun off mem => by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact off (a.handles _ hp))

theorem chain (a : Marked q H K ps) (old : Merger.Physical.Chain H 1 X) :
    Merger.Physical.Chain K 1 X := by
  have e : Merger.Physical.SharedHandle.Alignment.Effect H K (ps.map q.loc) :=
    ⟨a.live,fun _ _ _ rd off => (a.same _ (Merger.Physical.SharedHandle.Retained.read_live rd) _
      off).trans rd⟩
  exact e.chain old
end Marked

inductive Window (q : Model) (d : JoinDelete.Physical.Directory) (H : Rows 9)
    (stop tail : Word) : List Cell → List Cell → Prop
  | nil : Window q d H stop tail [] []
  | cons {x y : Cell} {X Y : List Cell}
      (head : Pair q d H x y (start X stop) (start Y tail)) (apart : Word.ptr x.addr≠stop)
      (rest : Window q d H stop tail X Y) : Window q d H stop tail (x::X) (y::Y)

theorem Window.more (a : Window q d H stop tail X Y) (b : Marked q H K ps) :
    Window q d K stop tail X Y := by
  have copy_ {i f u} (rd : FingerTree.Code.read H i f=some u) (ne : f≠2) :=
    (b.same _ (Merger.Physical.SharedHandle.Retained.read_live rd) _ (.inr ne)).trans rd
  induction a with
  | nil => exact .nil
  | @cons x y X Y head apart rest ih =>
    obtain ⟨edge,r,hit,xx,yy⟩ := head.payload
    have point := Finmap.mem_of_lookup_eq_some hit
    have px := b.same _ point 0 (.inr (by decide))
    have py := b.same _ point 1 (.inr (by decide))
    obtain ⟨u,found⟩ := Finmap.mem_iff.mp (b.live point)
    refine .cons ⟨(b.broad.same _ (Merger.Physical.SharedHandle.Retained.read_live head.handle) _
      (.inr (by decide)) (.inl head.apart)).trans head.handle,copy_ head.sibling (by decide),
      ⟨copy_ edge (by decide),_,found,?_,?_⟩,copy_ head.child (by decide),head.point,head.base,
      head.loc,head.apart,b.live head.active⟩ apart ih
    · simpa [FingerTree.Code.read,hit,found,xx] using px
    · simpa [FingerTree.Code.read,hit,found,yy] using py

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
