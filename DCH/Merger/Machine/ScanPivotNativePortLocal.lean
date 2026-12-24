module

public import DCH.Merger.Machine.ScanPivotNativePortFields
import Mathlib.Tactic

/-! Recover the compact input handles from actual source links. During replacement the starting cursor is the saved source predecessor, with a fallback to the source header. -/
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

namespace Zig.Port
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

open PaperReplace PaperReplace.Direct
open Cslib.Algorithms.Lean
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {name : Point → ℕ} {book : LocatorTable}
local notation "src_" => (c.outer.pad I)
local notation "dst_" => (c.outer.pad (I.replace d p L))
local notation "code_" => (c.code.paint ∅ (c.outer.pad I))
local notation "code'_" => (c.code.paint ∅ (c.outer.pad (I.replace d p L)))
local notation "freshName_" => (Tie.Book.extend v₀.book.next name (I.report (I.replace d p L)))

def host (h : Storage) (root prev : Word) (d : Bool) (L : List Point) : TimeM ℕ (List ℕ) := do
  TimeM.tick 9
  let begin_ := if prev=.nil then Word.ptr (byField h (SharedHandle.side d) root) else prev
  scan h 2 (Labelled.step h begin_) L

theorem start_cell (th : Thread h i (pre++ys)) :
    Labelled.step h (if ptr (lastAddr pre)=.nil then .ptr i else ptr (lastAddr pre))=head ys := by
  cases pre using List.reverseRecOn with
  | nil =>
    have field : FingerTree.Code.read h i 1=some (head ys) := by
      rw [th.forward.1];cases ys <;> rfl
    exact Labelled.step_eq field
  | append_singleton pre x =>
    rw [List.append_assoc,List.singleton_append] at th
    have link := (Position.fromThread th).after_
    have field : FingerTree.Code.read h x.addr 1=some (head ys) := by
      rw [link];cases ys <;> rfl
    simpa [ptr,lastAddr] using Labelled.step_eq field

theorem host_spec (st : Staged w J dir l r A B loc seen)
    (layout : cells d A B=pre++xs++post) (points : xs.map Cell.point=L)
    {root prev : Word} (home : root=.ptr dir) (cursor : prev=ptr (lastAddr pre)) :
    (host w.heap root prev d L).ret=L.map loc ∧
    (host w.heap root prev d L).time=14*L.length+11 := by
  have th : Thread w.heap (headers l r d) (cells d A B) := by
    cases d <;> first | exact st.roots.leftSource | exact st.roots.rightSource
  rw [layout,List.append_assoc] at th
  have field : byField w.heap (SharedHandle.side d) root=headers l r d := by
    simp [byField,home,st.directory.header d]
  have chain : Chain w.heap 1 (xs++post) := by
    have chain := th.cells
    clear th cursor layout
    induction pre with
    | nil => exact chain
    | cons a pre ih => exact ih chain.tail
  have addr (e) (he : e∈xs) : FingerTree.Code.read w.heap e.addr 2=some (.ptr ((loc ∘ Cell.point) e)) := by
    have here : e∈cells d A B := layout ▸ List.mem_append_left _ (List.mem_append_right _ he)
    exact (st.stable.rows _ (List.mem_map_of_mem (Retained.side_in here))).1
  have count : xs.length=L.length := by rw [←points,List.length_map]
  have spec := scan_spec chain count addr
  simp only [host,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,cursor,field,start_cell th,
    spec.1,spec.2,←List.map_map,points]
  exact ⟨trivial,by omega⟩

theorem inserted (up : Updated D d a w I dir l r A B es p L pre old post xs loc) :
    (host w.heap (w.regs 9) (w.regs 7) d L).ret=L.map loc ∧
    (host w.heap (w.regs 9) (w.regs 7) d L).time=14*L.length+11 :=
  host_spec (d:=d) (pre:=pre) (post:=post) up.historical (by cases d <;> rfl) up.inserts up.historical.roots.current up.before

theorem created (st : Staged w I dir l r A B loc seen) (d : Bool) :
    (host w.heap (w.regs 9) .nil d (I.side d)).ret=(I.side d).map loc ∧
    (host w.heap (w.regs 9) .nil d (I.side d)).time=14*(I.side d).length+11 :=
  host_spec (pre:=[]) (post:=[]) (xs:=cells d A B) st (by simp)
    (by cases d <;> first | exact st.left | exact st.right) st.roots.current rfl
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
