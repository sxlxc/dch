module

public import DCH.Merger.Machine.ScanPivotNativeZigSweep
import Mathlib.Tactic

/-! The opposing source header is selected by the public ownership tag. Its right finger is available through the tail backlink, even for empty input chains. -/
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

namespace Zig
open March
variable {x y z q : Point} {edge prior : Option Point} {P Q seen skipped : List Point} {t : Local}

def opposite : Small := .seq (load 1 3 7)
  (.branch (.equal 7 0) (load 9 3 7) (load 9 4 7))

def outer : Small := .seq opposite (.seq (load 7 8 7) (.branch (.equal 7 0) .skip (load 7 2 7)))

theorem whole (st : Staged w J dir l r A B loc seen) (dis : exclusive J)
    (cut : J.visible=left++arc++y::right) :
    ∃d Q,Slice J left arc right d (J.side d) Q y := by
  have mem : y∈J.visible := cut ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨g,own⟩ := Retained.visible_owned _ mem
  obtain ⟨Q,tail,part⟩ := List.append_of_mem own
  exact ⟨!g,Q,st.legal,dis,cut,⟨tail,by simpa using part⟩,⟨[],by simp⟩,fun _ _ hit => hit⟩

theorem opposite_exec (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (site : Slice J left arc right d P Q y) (cur : s.reg 1=.ptr (loc y))
    (nil_ : s.reg 0=.nil) (root : s.reg 9=.ptr dir) :
    opposite.exec s=some (s.put 7 (.ptr (headers l r d))) := by
  obtain ⟨tag,read,own⟩ := Mark.members st y site.visible false
  let m := s.put 7 tag
  have a : (load 1 3 7).exec s=some m := load_exec cur (heap ▸ read)
  have b : (load 9 (SharedHandle.side d) 7).exec m=some (m.put 7 (.ptr (headers l r d))) :=
    load_exec (i:=dir) root (by change FingerTree.Code.read s.heap _ _=_;rw [heap];exact st.directory.header d)
  have test : (Comparison.equal 7 0).target m=some (!d) := by
    cases d with
    | false =>
      have same : tag=.nil := by
        by_contra ne
        exact distinct site.dis (own.mp ne) site.own_y rfl
      simp [Comparison.target,m,Store.put,nil_,same]
    | true =>
      have ne : tag≠.nil := own.mpr site.own_y
      simp [Comparison.target,m,Store.put,nil_,ne]
  have out : m.put 7 (.ptr (headers l r d))=s.put 7 (.ptr (headers l r d)) := by simp [m,Store.put]
  cases d <;> simp only [opposite,Script.exec,a,Option.bind_some,test,Bool.not_false,Bool.not_true,
    ↓reduceIte,Bool.false_eq_true] <;> exact b.trans (congrArg some out)

theorem outer_exec (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (site : Slice J left arc right d P Q y) (cur : s.reg 1=.ptr (loc y))
    (nil_ : s.reg 0=.nil) (root : s.reg 9=.ptr dir) :
    outer.exec s=some (s.put 7 (Publish.encode loc (J.side d).getLast?)) := by
  let m := s.put 7 (.ptr (headers l r d))
  have a : opposite.exec s=some m := opposite_exec st heap site cur nil_ root
  have thread : Thread w.heap (headers l r d) (cells d A B) := by
    cases d <;> first | exact st.roots.leftSource | exact st.roots.rightSource
  have pts : (cells d A B).map Cell.point=J.side d := by cases d <;> first | exact st.left | exact st.right
  have b : (load 7 8 7).exec m=some (m.put 7 (word (cells d A B).getLast?)) :=
    load_exec (i:=headers l r d) rfl (heap ▸ tailRead thread)
  rw [←pts,List.getLast?_map]
  simp only [outer,Script.exec,a,Option.bind_some,b]
  cases eq : (cells d A B).getLast? with
  | none => simp [Comparison.target,m,word,Store.put,nil_,Publish.encode]
  | some z =>
    have hit := Retained.side_in (List.mem_of_getLast? eq)
    have read := (st.stable.rows _ (List.mem_map_of_mem hit)).1
    have c : (load 7 2 7).exec (m.put 7 (word (some z)))=
        some ((m.put 7 (word (some z))).put 7 (.ptr (loc z.point))) :=
      load_exec (i:=z.addr) rfl (heap ▸ read)
    have test : (Comparison.equal 7 0).target (m.put 7 (word (some z)))=some false := by
      simp [word,m,Comparison.target,Store.put,nil_]
    simp only [test,Option.bind_some,Bool.false_eq_true,↓reduceIte,c]
    simp [m,Store.put,Publish.encode]

end Zig

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
