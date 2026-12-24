module

public import DCH.Merger.Machine.ScanPivotNativeSilent
import Mathlib.Tactic

/-! The saved source neighbors, with the directory as endpoint fallback, expose both ends of a nonempty replacement packet in constant work. -/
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

namespace Mark

theorem split_edge {f : Fin 9} {base : ℕ} {front rest : List ℕ}
    (links : Links h f (base::(front++i::rest)) .nil) :
    FingerTree.Code.read h (front.getLast?.getD base) f=some (.ptr i) := by
  obtain ⟨cut,eq⟩ := split_guard base front
  rw [←List.cons_append,eq,List.append_assoc] at links
  exact ((links_append ..).mp links).2.1

theorem source_ends {base : ℕ} {x y : Cell}
    (chain : Thread h base (pre++xs++post))
    (first : xs.head?=some x) (last : xs.getLast?=some y) :
    FingerTree.Code.read h ((lastAddr pre).getD base) 1=some (.ptr x.addr) ∧
    FingerTree.Code.read h ((headAddr post).getD base) 8=some (.ptr y.addr) := by
  constructor
  · obtain ⟨ys,eq⟩ := List.head?_eq_some_iff.mp first
    have a := split_edge (base:=base) (front:=pre.map Cell.addr) (rest:=(ys++post).map Cell.addr)
      (i:=x.addr) (f:=1) (h:=h) (by simpa [eq,List.append_assoc] using chain.forward)
    simpa only [lastAddr,List.getLast?_map] using a
  · obtain ⟨ys,eq⟩ := List.getLast?_eq_some_iff.mp last
    have b := split_edge (base:=base) (front:=(post.map Cell.addr).reverse) (rest:=((pre++ys).map Cell.addr).reverse)
      (i:=y.addr) (f:=8) (h:=h) (by simpa [eq,List.reverse_append,List.append_assoc] using chain.backward)
    rwa [last_head] at b

def edgeBase (d : Bool) (i : Fin 10) : Small :=
  .branch (.equal i 0) (load 9 (SharedHandle.side d) i) .skip

theorem edgeBase_exec {idx : Fin 10} {o : Option ℕ} {root : ℕ}
    (blank : s.reg 0=.nil) (arg : s.reg 9=.ptr dir) (at_ : s.reg idx=ptr o)
    (header : FingerTree.Code.read s.heap dir (SharedHandle.side d)=some (.ptr root)) :
    (edgeBase d idx).exec s=some (s.put idx (.ptr (o.getD root))) := by
  cases o with
  | none =>
    simp [edgeBase,Script.exec,Comparison.target,blank,at_,ptr,load_exec (j:=idx) arg header]
  | some q =>
    have same : s.put idx (.ptr q)=s := by
      have value : s.reg idx=.ptr q := at_
      rw [←value];cases s;simp [Store.put]
    simp [edgeBase,Script.exec,Comparison.target,blank,at_,ptr,same]

def ends (d : Bool) : Small :=
  .seq (edgeBase d 7) <| .seq (edgeBase d 8) <|
  .seq (load 7 1 1) <| .seq (load 8 8 8) <|
  .seq (load 1 2 1) <| .seq (load 8 2 8) (assign (.copy 4 2))

theorem ends_exec (update : Updated D d a w I dir l r A B es p L pre old post xs loc)
    {x y : Cell} (first : xs.head?=some x) (last : xs.getLast?=some y) :
    let s : Local := ⟨w.regs,w.heap⟩
    ∃t,(ends d).exec s=some t ∧ t.heap=s.heap ∧
      t.reg 1=.ptr (loc x.point) ∧ t.reg 8=.ptr (loc y.point) ∧ t.reg 2=s.reg 4 ∧
      ∀j : Fin 10,j∈[0,4,5,9] → t.reg j=s.reg j := by
  let s : Local := ⟨w.regs,w.heap⟩
  have st := update.historical
  have thread : Thread w.heap (headers l r d) (pre++xs++post) := by
    cases d
    · exact st.roots.leftSource
    · exact st.roots.rightSource
  have inserted (c : Cell) (hc : c∈xs) : c∈first_++second_ := by
    have item : c∈pre++xs++post := List.mem_append_left _ (List.mem_append_right _ hc)
    apply Retained.side_in (d:=d)
    cases d <;> exact item
  obtain ⟨lhs,rhs⟩ := source_ends thread first last
  let b := s.put 7 (.ptr ((lastAddr pre).getD (headers l r d)))
  let c := b.put 8 (.ptr ((headAddr post).getD (headers l r d)))
  let e := c.put 1 (.ptr x.addr)
  let f := e.put 8 (.ptr y.addr)
  let g := f.put 1 (.ptr (loc x.point))
  let t := g.put 8 (.ptr (loc y.point))
  have ab : (edgeBase d 7).exec s=some b := edgeBase_exec update.empty st.roots.current update.before (st.directory.header d)
  have bc : (edgeBase d 8).exec b=some c := edgeBase_exec (s:=b) update.empty st.roots.current update.after_ (st.directory.header d)
  have ce : (load 7 1 1).exec c=some e := load_exec rfl lhs
  have ef : (load 8 8 8).exec e=some f := load_exec rfl rhs
  have fg : (load 1 2 1).exec f=some g := load_exec (i:=x.addr) rfl
    (st.stable.rows _ (List.mem_map_of_mem (inserted x (List.mem_of_head? first)))).1
  have gt : (load 8 2 8).exec g=some t := load_exec (i:=y.addr) rfl
    (st.stable.rows _ (List.mem_map_of_mem (inserted y (List.mem_of_getLast? last)))).1
  refine ⟨t.put 2 (t.reg 4),?_,rfl,rfl,rfl,rfl,?_⟩
  · change (ends d).exec s=some _
    simp only [ends,Script.exec,ab,bc,ce,ef,fg,gt,Option.bind_some,assign,Atom.exec,Assignment.eval]
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> rfl
end Mark

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
