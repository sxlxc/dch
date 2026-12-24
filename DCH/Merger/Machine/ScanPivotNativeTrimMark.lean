module

public import DCH.Merger.Machine.ScanPivotNativeTrimSweep
import Mathlib.Tactic

/-! Write the bypass marker into field five of the private merger directory. Retrieve it by at most a predecessor read and a handle read using the old left source guard returned by the splice. -/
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

namespace Zig.Trim
open March
variable {x y z q : Point} {edge barrier : Option Point} {P Q seen skipped U V : List Point} {t : Local}

def follow : Small := .branch (.equal 7 0) .skip (load 7 2 7)
def previous : Small := .branch (.equal 7 0) .skip (.seq (load 7 8 7) follow)
def mark : Small := .seq previous (.atom (.write 9 5 7))

theorem follow_exec {prior : Option Cell} (cur : s.reg 7=word prior) (nil_ : s.reg 0=.nil)
    (ref : ∀c∈prior,FingerTree.Code.read s.heap c.addr 2=some (.ptr (loc c.point))) :
    follow.exec s=some (s.put 7 (Publish.encode loc (prior.map Cell.point))) := by
  cases prior with
  | none =>
    have zero : s.reg 7=.nil := cur
    have same : s.put 7 .nil=s := by rw [←zero];cases s;simp [Store.put]
    simp [follow,Script.exec,Comparison.target,zero,nil_,Publish.encode,same]
  | some c =>
    have step : (load 7 2 7).exec s=some (s.put 7 (.ptr (loc c.point))) := load_exec cur (ref c rfl)
    simp [follow,Script.exec,Comparison.target,cur,word,nil_,Publish.encode,step]

theorem previous_exec (st : Staged w J dir l r A B loc seen)
    (shape : cells d A B=pre++xs++post) (heap : s.heap=w.heap) (nil_ : s.reg 0=.nil)
    (lo : s.reg 7=ptr (lastAddr pre)) :
    previous.exec s=some (s.put 7 (Publish.encode loc (pre.map Cell.point).dropLast.getLast?)) := by
  cases pre using List.reverseRecOn with
  | nil =>
    have zero : s.reg 7=.nil := lo
    have same : s.put 7 .nil=s := by rw [←zero];cases s;simp [Store.put]
    simp [previous,Script.exec,Comparison.target,zero,nil_,Publish.encode,same]
  | append_singleton pre c =>
    have cur : s.reg 7=.ptr c.addr := by simpa [ptr,lastAddr] using lo
    have thread : Thread w.heap (headers l r d) (cells d A B) := by
      cases d <;> first | exact st.roots.leftSource | exact st.roots.rightSource
    have cut : cells d A B=pre++c::(xs++post) := by simp [shape]
    have pos := Position.fromThread (cut ▸ thread)
    let b := s.put 7 (word pre.getLast?)
    have read : (load 7 8 7).exec s=some b := load_exec cur (heap ▸ pos.before)
    have ref : ∀z∈pre.getLast?,FingerTree.Code.read b.heap z.addr 2=some (.ptr (loc z.point)) := by
      intro z hz
      have mem : z∈cells d A B := cut ▸ List.mem_append_left _ (List.mem_of_mem_getLast? hz)
      change FingerTree.Code.read s.heap _ _=_
      rw [heap]
      exact (st.stable.rows _ (List.mem_map_of_mem (Retained.side_in mem))).1
    have next := follow_exec (s:=b) (prior:=pre.getLast?) rfl nil_ ref
    have test : (Comparison.equal 7 0).target s=some false := by simp [Comparison.target,nil_,cur]
    simp only [previous,Script.exec,test,Option.bind_some,Bool.false_eq_true,↓reduceIte,read,next]
    simp [b,Store.put]

def withMarker (w : Memory) (dir : ℕ) (loc : Point → ℕ) (U : List Point) : Memory :=
  let val := Publish.encode loc U.dropLast.getLast?
  ⟨Function.update w.regs 7 val,setField w.heap dir 5 val⟩

theorem mark_exec (update : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (eq : pre.map Cell.point=U) :
    let b := withMarker w dir loc U
    mark.exec ⟨w.regs,w.heap⟩=some ⟨b.regs,b.heap⟩ := by
  let s : Local := ⟨w.regs,w.heap⟩
  have pos : cells d first_ second_=pre++xs++post := by cases d <;> rfl
  have step := previous_exec (s:=s) update.historical pos rfl update.empty update.before
  have dir_ : s.reg 9=.ptr dir := update.historical.roots.current
  obtain ⟨_,lk,_⟩ := fetch update.historical.roots.leftHeader
  rw [eq] at step
  change mark.exec s=some _
  simp only [mark,Script.exec,step,Option.bind_some]
  simp [Atom.exec,Store.put,s,update.historical.roots.current,lk,withMarker,setField]

end Zig.Trim

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
