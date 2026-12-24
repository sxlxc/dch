module

public import DCH.Merger.Machine.ScanPivotNativeZigTrail
import Mathlib.Tactic

/-! Read the source predecessor for a visible or a hidden finger. The code determines the source from the handle’s ownership slots, follows its occurrence link and returns the predecessor handle. -/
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

variable {idx : Fin 10}

theorem locate_source (st : Staged w J dir l r A B loc seen) (dis : exclusive J)
    (cut : ∃tail,J.side d=P++x::tail) :
    ∃i prev,FingerTree.Code.read w.heap (loc x) (SharedHandle.side d)=some (.ptr i) ∧
      (d=true → FingerTree.Code.read w.heap (loc x) 3=some .nil) ∧
      FingerTree.Code.read w.heap i 8=some (word prev) ∧ prev.map Cell.point=P.getLast? ∧
      ∀z∈prev,FingerTree.Code.read w.heap z.addr 2=some (.ptr (loc z.point)) := by
  obtain ⟨tail,eq⟩ := cut
  have pts : (cells d A B).map Cell.point=J.side d := by
    cases d <;> first | exact st.left | exact st.right
  obtain ⟨pre,rest,part,agree,eq'⟩ := List.map_eq_append_iff.mp (pts.trans eq)
  obtain ⟨u,post,split,up,_⟩ := List.map_eq_cons_iff.mp eq'
  have shape : cells d A B=pre++u::post := by rw [part,split]
  have thread : Thread w.heap (headers l r d) (cells d A B) := by
    cases d <;> first | exact st.roots.leftSource | exact st.roots.rightSource
  have here : u∈cells d A B := shape ▸ List.mem_append_right _ List.mem_cons_self
  have pos := Position.fromThread (shape ▸ thread)
  obtain ⟨_,valid⟩ := (st.refs _ (List.mem_map_of_mem (Retained.side_in here))).1
  have own := valid.shell d
  rw [occurrence_side,partner_eq (Clip.ordered st d) here] at own
  refine ⟨u.addr,pre.getLast?,up ▸ own,?_,pos.before,?_,?_⟩
  · rintro rfl
    have none_ : (occurrences A B u.point).atSide false=none := by
      cases h : (occurrences A B u.point).atSide false with
      | none => rfl
      | some v =>
        have lookup := h
        rw [occurrence_side] at lookup
        have inside : v∈A := List.mem_of_find?_eq_some lookup
        have same := (valid.rows false v h).1
        have lhs : x∈J.side false := up ▸ same ▸ (show v.point∈J.left from st.left ▸ List.mem_map_of_mem inside)
        have rhs : x∈J.side true := eq ▸ List.mem_append_right _ List.mem_cons_self
        exact False.elim (distinct dis lhs rhs rfl)
    simpa [SharedHandle.side,none_,ptr,←up] using valid.shell false
  · rw [←List.getLast?_map,agree]
  · intro z hz
    have prior : z∈cells d A B := shape ▸ List.mem_append_left _ (List.mem_of_mem_getLast? hz)
    exact (st.stable.rows _ (List.mem_map_of_mem (Retained.side_in prior))).1

def shell (idx : Fin 10) : Small := .seq (load idx 3 7)
  (.branch (.equal 7 0) (load idx 4 7) .skip)

def priorLink (idx : Fin 10) : Small := .seq (shell idx)
  (.seq (load 7 8 7) (.branch (.equal 7 0) .skip (load 7 2 7)))

theorem shell_exec (cur : s.reg idx=.ptr (loc x)) (ne : idx≠7) (nil_ : s.reg 0=.nil)
    (own : FingerTree.Code.read s.heap (loc x) (SharedHandle.side d)=some (.ptr i))
    (absent : d=true → FingerTree.Code.read s.heap (loc x) 3=some .nil) :
    (shell idx).exec s=some (s.put 7 (.ptr i)) := by
  cases d with
  | false =>
    have a : (load idx 3 7).exec s=some (s.put 7 (.ptr i)) := load_exec cur own
    simp [shell,Script.exec,a,Comparison.target,Store.put,nil_]
  | true =>
    have a : (load idx 3 7).exec s=some (s.put 7 .nil) := load_exec cur (absent rfl)
    have b : (load idx 4 7).exec (s.put 7 .nil)=some ((s.put 7 .nil).put 7 (.ptr i)) :=
      load_exec (i:=loc x) (by simp [Store.put,ne,cur]) own
    have test : (Comparison.equal 7 0).target (s.put 7 .nil)=some true := by simp [Comparison.target,Store.put,nil_]
    simp only [shell,Script.exec,a,Option.bind_some,test,↓reduceIte,b]
    simp [Store.put]

theorem prior_exec (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap) (dis : exclusive J)
    (cut : ∃tail,J.side d=P++x::tail) (cur : s.reg idx=.ptr (loc x)) (ne : idx≠7)
    (nil_ : s.reg 0=.nil) :
    (priorLink idx).exec s=some (s.put 7 (Publish.encode loc P.getLast?)) := by
  obtain ⟨i,prev,own,absent,before,agree,ref⟩ := locate_source st dis cut
  have a := shell_exec cur ne nil_ (d:=d) (heap ▸ own) (fun h => heap ▸ absent h)
  let m := s.put 7 (.ptr i)
  change (shell idx).exec s=some m at a
  have b : (load 7 8 7).exec m=some (m.put 7 (word prev)) := load_exec (i:=i) rfl (heap ▸ before)
  rw [←agree]
  cases prev with
  | none =>
    simp only [priorLink,Script.exec,a,Option.bind_some,b]
    simp [Comparison.target,m,word,Store.put,nil_,Publish.encode]
  | some z =>
    have c : (load 7 2 7).exec (m.put 7 (word (some z)))=
        some ((m.put 7 (word (some z))).put 7 (.ptr (loc z.point))) :=
      load_exec (i:=z.addr) rfl (heap ▸ ref z rfl)
    simp only [priorLink,Script.exec,a,Option.bind_some,b]
    have test : (Comparison.equal 7 0).target (m.put 7 (word (some z)))=some false := by
      simp [word,m,Comparison.target,Store.put,nil_]
    simp only [test,Option.bind_some,Bool.false_eq_true,↓reduceIte,c]
    simp [m,Store.put,Publish.encode]

end Zig

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
