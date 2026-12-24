module

public import DCH.Merger.Machine.ScanPivotNativeGlideClimb
import Mathlib.Tactic

/-! Both ends of the forward search are read through source links. No point lookup is needed. -/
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

namespace Zig.Glide
open March Memo
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

def follow (src : Fin 10) (g : Bool) : Small := .seq (load src (SharedHandle.side g) 7)
  (.seq (load 7 1 7) (.branch (.equal 7 0) .skip (load 7 2 7)))

theorem follow_exec {src : Fin 10} {j : ℕ} (at_ : s.reg src=.ptr j) (zero : s.reg 0=.nil)
    (own : FingerTree.Code.read s.heap j (SharedHandle.side g)=some (.ptr i))
    (after_ : FingerTree.Code.read s.heap i 1=some (word xs.head?))
    (ref : ∀z∈xs.head?,FingerTree.Code.read s.heap z.addr 2=some (.ptr (loc z.point))) :
    (follow src g).exec s=some (s.put 7 (Publish.encode loc (xs.map Cell.point).head?)) := by
  let b := s.put 7 (.ptr i)
  have a : (load src (SharedHandle.side g) 7).exec s=some b := load_exec at_ own
  have c : (load 7 1 7).exec b=some (b.put 7 (word xs.head?)) := load_exec (i:=i) rfl after_
  cases xs with
  | nil =>
    simp only [follow,Script.exec,a,Option.bind_some,c]
    simp [Comparison.target,b,word,Store.put,zero,Publish.encode]
  | cons z tail_ =>
    have end_ : (load 7 2 7).exec (b.put 7 (word (some z)))=
        some ((b.put 7 (word (some z))).put 7 (.ptr (loc z.point))) :=
      load_exec (i:=z.addr) rfl (ref z rfl)
    have test : (Comparison.equal 7 0).target (b.put 7 (word (some z)))=some false := by
      simp [word,b,Comparison.target,Store.put,zero]
    simp only [follow,Script.exec,a,Option.bind_some,c,List.head?_cons,test,
      Bool.false_eq_true,↓reduceIte,end_]
    simp [b,Store.put,Publish.encode]

theorem follow_start (g : Bool) (st : Staged w I dir l r A B loc seen) (heap : s.heap=w.heap)
    (root : s.reg 9=.ptr dir) (zero : s.reg 0=.nil) :
    (follow 9 g).exec s=some (s.put 7 (Publish.encode loc (I.side g).head?)) := by
  have thread : Thread w.heap (headers l r g) (cells g A B) := by
    cases g <;> first | exact st.roots.leftSource | exact st.roots.rightSource
  have pts : (cells g A B).map Cell.point=I.side g := by
    cases g <;> first | exact st.left | exact st.right
  rw [←pts]
  apply follow_exec root zero (heap ▸ st.directory.header g)
  · rw [heap,thread.forward.1];cases cells g A B <;> rfl
  · intro z hz
    have mem : z∈cells g A B := List.mem_of_mem_head? hz
    exact heap ▸ (st.stable.rows _ (List.mem_map_of_mem (Retained.side_in mem))).1

theorem follow_next (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (cut : J.side g=P++x::Q) (cur : s.reg 4=.ptr (loc x)) (zero : s.reg 0=.nil) :
    (follow 4 g).exec s=some (s.put 7 (Publish.encode loc Q.head?)) := by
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
  apply follow_exec cur zero (heap ▸ own)
  · exact heap ▸ pos.after_
  · intro z hz
    have mem : z∈cells g A B := shape ▸ List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_of_mem_head? hz))
    exact heap ▸ (st.stable.rows _ (List.mem_map_of_mem (Retained.side_in mem))).1

end Zig.Glide

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
