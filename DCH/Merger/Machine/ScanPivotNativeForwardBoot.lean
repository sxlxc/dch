module

public import DCH.Merger.Machine.ScanPivotNativeForwardLayout
import Mathlib.Tactic

/-! Seed the candidate cursor at the old source predecessor or, at the left boundary, the edited source head. Save the initial guard in register nine. -/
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

def begin_ (d : Bool) : Small :=
  .seq (.branch (.equal 7 0) (follow 9 d) Trim.follow)
    (ops [.assignment (.copy 7 1),.assignment (.copy 4 9),.assignment (.clear 2)])

theorem begin_exec (up : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (view : Tie.Cut I d p L U V) (before : pre.map Cell.point=U)
    (arg : w.regs 4=.ptr (loc b)) :
    let s : Local := ⟨w.regs,w.heap⟩
    ∃t,(begin_ d).exec s=some t ∧ Cursor t loc b (U.getLast?.toList++L++V) ∧
      t.heap=w.heap ∧ t.reg 5=w.regs 5 ∧ t.reg 9=.ptr (loc b) := by
  let s : Local := ⟨w.regs,w.heap⟩
  let key_ := Publish.encode loc (U.getLast?.toList++L++V).head?
  let m := s.put 7 key_
  have zero : s.reg 0=.nil := up.empty
  have own : s.reg 7=ptr (lastAddr pre) := up.before
  have init : (.branch (.equal 7 0) (follow 9 d) Trim.follow : Small).exec s=some m := by
    cases pre using List.reverseRecOn with
    | nil =>
      have eq : U=[] := before.symm
      have cmp : (Comparison.equal 7 0).target s=some true :=
        by simp [Comparison.target,zero,own,ptr,lastAddr]
      have start := follow_start d up.historical (s:=s) rfl up.historical.roots.current zero
      have same : U.getLast?.toList++L++V=(target_).side d := by simp [eq,view.after]
      rw [Script.exec,cmp]
      simpa [m,key_,same] using start
    | append_singleton pre c =>
      have cmp : (Comparison.equal 7 0).target s=some false :=
        by simp [Comparison.target,zero,own,ptr,lastAddr]
      have step : s.reg 7=word (some c) := by simp [word,own,ptr,lastAddr]
      have shape : cells d (RemovalModel.chain d A B (pre++[c]) xs post false)
          (RemovalModel.chain d A B (pre++[c]) xs post true)=(pre++[c])++xs++post := by cases d <;> rfl
      have mem : c∈cells d (RemovalModel.chain d A B (pre++[c]) xs post false)
          (RemovalModel.chain d A B (pre++[c]) xs post true) := by simp [shape]
      have read : FingerTree.Code.read s.heap c.addr 2=some (.ptr (loc c.point)) :=
        (up.historical.stable.rows _ (List.mem_map_of_mem (Retained.side_in mem))).1
      have act := Trim.follow_exec (loc:=loc) (prior:=some c) step zero
        (fun z hz => (Option.some.inj hz) ▸ read)
      rw [Script.exec,cmp]
      simpa [m,key_,←before] using act
  let t := ((m.put 1 (m.reg 7)).put 9 (m.reg 4)).put 2 .nil
  exact ⟨t,by change (begin_ d).exec s=_;rw [begin_,Script.exec,init];rfl,
    ⟨zero,rfl,arg,rfl⟩,rfl,rfl,arg⟩

end Zig.Forward

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
