module

public import DCH.Merger.Machine.ScanPivotNativeForwardGeometry
import Mathlib.Tactic

/-! Successor probes on either source navigate the real shared handles through their occurrence records. -/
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
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Forward
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

theorem cursor_next {src : Fin 10} (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (cut : J.side g=P++x::Q) (cur : s.reg src=.ptr (loc x)) (zero : s.reg 0=.nil) :
    (follow src g).exec s=some (s.put 7 (Publish.encode loc Q.head?)) := by
  have pts : (cells g A B).map Cell.point=J.side g := by
    cases g <;> first | exact st.left | exact st.right
  obtain ⟨pre,rest,part,_,eq'⟩ := List.map_eq_append_iff.mp (pts.trans cut)
  obtain ⟨u,post,split,up,next_⟩ := List.map_eq_cons_iff.mp eq'
  have shape : cells g A B=pre++u::post := by rw [part,split]
  have thread : Thread w.heap (headers l r g) (cells g A B) := by
    cases g <;> first | exact st.roots.leftSource | exact st.roots.rightSource
  have here : u∈cells g A B := shape ▸ List.mem_append_right _ List.mem_cons_self
  have pos := Position.fromThread (shape ▸ thread)
  obtain ⟨_,valid⟩ := (st.refs _ (List.mem_map_of_mem (Retained.side_in here))).1
  have own := valid.shell g
  rw [occurrence_side,partner_eq (Clip.ordered st g) here,up] at own
  rw [←next_]
  apply Glide.follow_exec cur zero (heap ▸ own)
  · exact heap ▸ pos.after_
  · intro z hz
    have mem : z∈cells g A B := shape ▸ List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_of_mem_head? hz))
    exact heap ▸ (st.stable.rows _ (List.mem_map_of_mem (Retained.side_in mem))).1


def look (d : Bool) : Small := .seq (follow 1 d) check
def challenge (d : Bool) : Small := .seq (follow 4 (!d)) decideMore

theorem look_exec (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (pair : Pair s loc b x) (cut : J.side d=P++x::Q) :
    ∃t,(look d).exec s=some t ∧ Tangent.Frame s t ∧ t.reg 1=s.reg 1 ∧
      t.reg 7=Publish.encode loc Q.head? ∧ (t.reg 2=.nil ↔ Passes b x Q.head?) := by
  let m := s.put 7 (Publish.encode loc Q.head?)
  have read : (follow 1 d).exec s=some m := cursor_next st heap cut pair.right pair.nil_
  have base : ∀z∈Q.head?,Tangent.At m.heap (loc z) z := by
    intro z hz
    have inside : z∈J.side d := cut ▸ List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_of_mem_head? hz))
    change Tangent.At s.heap _ _
    rw [heap]
    exact Tangent.fields st (Tangent.side_subset J _ (List.mem_toFinset.mpr inside))
  have args : Pair m loc b x := ⟨pair.nil_,pair.left,pair.right,pair.a,pair.b⟩
  obtain ⟨t,run,f,ok⟩ := check_exec args rfl base
  exact ⟨t,by simp only [look,Script.exec,read,Option.bind_some,run],
    (prior_frame _).trans f.toFrame,f.right,f.cand,ok⟩

theorem challenge_exec (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (pair : Pair s loc b x) (cut : J.side (!d)=P++b::Q) :
    ∃t,(challenge d).exec s=some t ∧ Tangent.Frame s t ∧ t.reg 1=s.reg 1 ∧
      t.reg 7=Publish.encode loc Q.head? ∧ (t.reg 2=.nil ↔ More b x Q.head?) := by
  let m := s.put 7 (Publish.encode loc Q.head?)
  have read : (follow 4 (!d)).exec s=some m := cursor_next st heap cut pair.left pair.nil_
  have base : ∀z∈Q.head?,Tangent.At m.heap (loc z) z := by
    intro z hz
    have inside : z∈J.side (!d) := cut ▸ List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_of_mem_head? hz))
    change Tangent.At s.heap _ _
    rw [heap]
    exact Tangent.fields st (Tangent.side_subset J _ (List.mem_toFinset.mpr inside))
  have args : Pair m loc b x := ⟨pair.nil_,pair.left,pair.right,pair.a,pair.b⟩
  obtain ⟨t,run,f,ok⟩ := more_exec args rfl base
  exact ⟨t,by simp only [challenge,Script.exec,read,Option.bind_some,run],
    (prior_frame _).trans f.toFrame,f.right,f.cand,ok⟩

end Zig.Forward

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
