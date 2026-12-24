module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowTape
import Mathlib.Tactic

/-! Derive backward passes and the optional right jump from physical predecessor and successor links. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
open PointerMachine HeapFrame Parametric Outer Catalog Kinetic Epoch.Group Group.Native IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
open IntervalTree.BucketMemory.Native.Historical (Preserves)
open scoped Classical
namespace Marker
variable {g : Point → ℕ} {ps xs ys : List Point} {p q : Point} {c : Config}
  {w frame book next after : Rows 6} {s t : Desk} {piece : Piece} {pieces_ : List Piece}
  {head_ tag : Word} {fb : Fallback} {x : Fin 6 → Word}

open Merger.Physical.SourceSplice (nextAt)
variable {m : Rows 6} {loc : Point → ℕ} {left_ right_ : List Piece} {b : Piece}

theorem Tape.to_next (t : Tape m loc g (left_++b::right_)) :
    Linked m (.ptr (loc b.last)) 1 (startAt loc (right_.flatMap Piece.points)) := by
  have fwd := t.next
  simp only [List.flatMap_append,List.flatMap_cons,cells,List.map_append] at fwd
  have body := (split_front _ _ _).mp ((split_front _ _ _).mp fwd).2
  have here : forward m (cells loc b.points) (startAt loc (right_.flatMap Piece.points)) := body.1
  obtain ⟨is,eq⟩ := last_cell loc b
  have parts : cells loc b.points=is.reverse++[loc b.last] := by
    simpa using congrArg List.reverse eq
  rw [parts,split_front] at here
  exact here.2.1

theorem Tape.exit_ (t : Tape m loc g (left_++b::right_)) :
    Peek m (edgeAt loc g left_).cell (edgeAt loc g left_).tag ∧
      (edgeAt loc g left_).tag≠.ptr (g b.last) := by
  induction left_ using List.reverseRecOn with
  | nil => exact ⟨.inl ⟨rfl,rfl⟩,by simp [edgeAt,empty]⟩
  | append_singleton bs a _ =>
    rw [active_edge]
    have tag := t.tags a (by simp) a.last a.last_mem
    have nd := t.unique
    simp only [List.map_append,List.map_cons,List.append_assoc,List.singleton_append,
      List.nodup_append,List.nodup_cons,List.mem_cons,not_or] at nd
    exact ⟨.inr ⟨_,rfl,tag⟩,fun eq => nd.2.1.1.1 (Word.ptr.inj eq)⟩

theorem Tape.segment (t : Tape m loc g (left_++b::right_)) :
    Segment m (edge loc g b) (edgeAt loc g left_) (.ptr (loc b.first)) b.points.length := by
  obtain ⟨peek,ne⟩ := t.exit_
  refine ⟨?_,peek,ne⟩
  have path := t.back
  simp only [List.flatMap_append,List.flatMap_cons,cells,List.map_append,List.reverse_append] at path
  rw [List.append_assoc,split_back] at path
  have back : backward m (cells loc b.points).reverse (finishAt loc (left_.flatMap Piece.points)) :=
    ((split_back _ _ _).mp path.2).1
  rw [finish_chain loc g] at back
  have marked : Trail m (.ptr (g b.last)) (cells loc b.points).reverse (edgeAt loc g left_).cell := by
    apply trail_of back
    intro i hit
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hit)
    exact t.tags b (by simp) x hx
  obtain ⟨is,eq⟩ := last_cell loc b
  refine ⟨loc b.last,is,rfl,?_,?_,?_⟩
  · rw [←eq,List.length_reverse,cells,List.length_map]
  · rw [←eq];exact marked
  intro w
  rw [←eq,front_cell]

theorem Tape.reach (t : Tape m loc g (left_++b::right_)) :
    Reach m (edge loc g b) (lineCount right_.head?.toList) := by
  refine ⟨_,t.to_next,?_⟩
  cases right_ with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons a as =>
    refine .inr ⟨edge loc g a,loc a.first,rfl,t.tags a (by simp) _ (.head _),
      t.pins a (by simp),?_⟩
    have next : Tape m loc g ((left_++[b])++a::as) := by simpa using t
    have seg := next.segment
    rw [active_edge] at seg
    rw [show lineCount (a::as).head?.toList=a.points.length from by simp [lineCount]]
    exact seg

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
