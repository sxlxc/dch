module

public import DCH.Parametric.TraceLegality
import Mathlib.Tactic

/-! The real published view determines the exact canonical ticket domain. No newly written ticket may still be in the unchanged part of that view. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {V : Type} {E : ℕ→ℕ}

def FreshWrites (tag : Point→ℕ) (s : Mutable V) : SecondaryCall → Prop
  | .erase _ => True
  | .publish ids born =>
    (reportHandles tag born).Nodup ∧
      ∀i∈reportHandles tag born,s.db.links.canonical.owner i≠none → i∈ids

def FreshTrace (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ)
    (s : Mutable V) : List SecondaryCall → Prop
  | [] => True
  | x::xs => FreshWrites tag s x ∧ FreshTrace hp point tag j (x.exec hp point tag j s).ret xs

theorem fresh_append (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ)
    (s : Mutable V) (xs ys : List SecondaryCall) :
    FreshTrace hp point tag j s (xs++ys) ↔
      FreshTrace hp point tag j s xs ∧
        FreshTrace hp point tag j (SecondaryCall.run hp point tag j s xs).ret ys := by
  induction xs generalizing s with
  | nil => simp [FreshTrace,SecondaryCall.run]
  | cons c xs ih => simp only [List.cons_append,FreshTrace,SecondaryCall.run,ih,and_assoc]

theorem window_fresh {h g} {hp : VerticalHeap V E} {point tag s pool}
    {vs ws : List (View h)}
    (stage : Stage g hp point tag s pool (payloads vs)) (sep : separate ws)
    (decode : ∀p∈covered ws,point (tag p)=p)
    (frame old born : List Payload) (prior : (payloads vs).Perm (frame++old))
    (now : (payloads ws).Perm (frame++born)) :
    FreshWrites tag s (.publish (reportHandles tag old) born) := by
  obtain ⟨A,_,pub⟩ := stage.valid
  have all_ := (perm_handles tag now).nodup_iff.mp (frame_nodup sep tag point decode)
  rw [handles_append,List.nodup_append] at all_
  refine ⟨all_.2.1,?_⟩
  intro i new_ old_
  obtain ⟨u,rd⟩ := Option.ne_none_iff_exists'.mp old_
  have mem := (pub i (s.bounds i,A i)).mp (by simp [readRecord,rd])
  have hit := (perm_handles tag prior).mem_iff.mp (mem_reportHandles.mpr ⟨_,mem⟩)
  rw [handles_append] at hit
  exact (List.mem_append.mp hit).resolve_left fun belongs => all_.2.2 i belongs i new_ rfl

theorem exchange_fresh {h g} {hp : VerticalHeap V E} {point tag s pool}
    (frame old born : List (View h))
    (stage : Stage g hp point tag s pool (payloads (old++frame)))
    (sep : separate (born++frame)) (decode : ∀p∈covered (born++frame),point (tag p)=p) :
    FreshWrites tag s (.publish (reportHandles tag (payloads old)) (payloads born)) := by
  have flip (vs : List (View h)) : (payloads (vs++frame)).Perm (payloads frame++payloads vs) := by
    unfold payloads; rw [List.flatMap_append]; exact List.perm_append_comm
  exact window_fresh stage sep decode _ _ _ (flip old) (flip born)

end DCH.Parametric.Outer.Catalog
