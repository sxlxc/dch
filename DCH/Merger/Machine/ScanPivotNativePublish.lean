module

public import DCH.Merger.Machine.ScanPivotNativePorts
import Mathlib.Tactic

/-! The native report walk follows each incoming bridge or source predecessor, allocates one transfer row per output and stitches the new public interval. Both loops share the fork’s original register file. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc : Point → ℕ} {left arc right : List Point}

def stitched (h : Storage) (loc : Point → ℕ) (left arc right : List Point) :=
  applyEdits h (stitch (left.getLast?.map loc) (right.head?.map loc) (arc.map loc))

theorem asNodes {P : Routine R F} {ids as_ : List ℕ} {t : Word}
    (ns : Nodes (interface P) h t ids as_) : Nodes SharedHandle.Creation.program h t ids as_ := by
  induction ns with
  | nil => exact .nil
  | cons at_ val _ ih => exact .cons at_ val ih

def publish : Routine 10 9 := .seq 0 (narrow report collectProgram) (narrow report sew)

theorem publish_runs (state : Staged m I dir l r A B loc L) (cut : I.visible=left++arc++right)
    (heap : s.heap=m.heap) (installed : Incoming s.heap I loc)
    (cur : s.reg 1=Publish.encode loc (left++arc).getLast?)
    (lo : s.reg 4=Publish.encode loc left.getLast?) (hi : s.reg 5=Publish.encode loc right.head?)
    (zero : s.reg 3=.scalar 0) (nil_ : s.reg 0=.nil) (empty : s.reg 2=.nil) :
    ∃ t ids,publish.Runs s t (publishCost arc.length) (s.size+arc.length) ∧
      Allocated (stitched s.heap loc left arc right) t.heap ids ∧
      Nodes SharedHandle.Creation.program t.heap (t.reg 2) ids (arc.map loc) := by
  have injective : Set.InjOn loc (upperVertices I.points) := fun _ hq _ ht =>
    state.unique _ (state.mem_visible (mem_upperChain.mpr hq)) _ (state.mem_visible (mem_upperChain.mpr ht))
  have live (q) (hq : q∈I.visible) : loc q∈s.heap.keys := by
    obtain ⟨_,va⟩ := (state.refs _ (state.mem_visible hq)).1
    rw [heap];exact Retained.read_live va.primary
  let low := left.getLast?.map loc
  let high := right.head?.map loc
  have lower : s.reg 4=name low := by simpa [low,name,Publish.encode,Option.map_map,Function.comp_def] using lo
  have upper : s.reg 5=name high := by simpa [high,name,Publish.encode,Option.map_map,Function.comp_def] using hi
  have alive (a) (ha : a∈low.toList++arc.map loc++high.toList) : a∈s.heap.keys := by
    rcases List.mem_append.mp ha with front|back
    · rcases List.mem_append.mp front with ll|mem
      · obtain ⟨q,mem,rfl⟩ := Option.mem_map.mp (Option.mem_toList.mp ll)
        exact live q (cut ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_getLast? mem)))
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
        exact live q (cut ▸ List.mem_append_left _ (List.mem_append_right _ hq))
    · obtain ⟨q,mem,rfl⟩ := Option.mem_map.mp (Option.mem_toList.mp back)
      exact live q (cut ▸ List.mem_append_right _ (List.mem_of_mem_head? mem))
  obtain ⟨t,ids,walk,al,ns,s1,s3,s5,s19⟩ :=
    publish_local loc injective installed (fun _ h => heap ▸ PaperReplace.staged_source state h)
      left arc right cut (widen s) rfl cur lo zero nil_ empty
  obtain ⟨u,join_,alloc,packet⟩ := sew_runs al ns alive (s1.trans lower) (s3.trans upper)
    (s5.trans nil_) (s19.trans zero)
  have first := runs report _ collect_fits walk
  rw [select_widen] at first
  have last := runs report _ sew_fits join_
  rw [List.length_map] at last
  exact ⟨select report u,ids,(Routine.seq_runs 0 first last).mono le_rfl
    (max_le le_rfl first.output_size),alloc,asNodes packet⟩

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
