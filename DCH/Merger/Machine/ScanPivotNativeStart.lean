module

public import DCH.Merger.Machine.ScanPivotNativeColumns
import Mathlib.Tactic

/-! At an open right end the machine selects the last point of the union from the accessible source headers. This includes two empty sources. -/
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

def tails : Small := .seq (load 9 3 1) <| .seq (load 9 4 2) <|
  .seq (load 1 8 1) (load 2 8 2)

def openEnd : Small := .seq tails (.seq extreme (.branch (.equal 1 0) .skip (load 1 2 1)))

theorem tail_exec (state : Staged m I dir l r A B loc L)
    (heap : s.heap=m.heap) (root : s.reg 9=.ptr dir) :
    ∃ t,tails.exec s=some t ∧ t.reg 1=word A.getLast? ∧ t.reg 2=word B.getLast? ∧ Kept s t := by
  let u := s.put 1 (.ptr l)
  let v := u.put 2 (.ptr r)
  let t := v.put 1 (word A.getLast?)
  have a : (load 9 3 1).exec s=some u := load_exec root (heap ▸ state.roots.leftHeader)
  have b : (load 9 4 2).exec u=some v := load_exec (i:=dir) root (by
    change FingerTree.Code.read s.heap _ _=_
    rw [heap];exact state.roots.rightHeader)
  have c : (load 1 8 1).exec v=some t := load_exec (i:=l) rfl (by
    change FingerTree.Code.read s.heap _ _=_
    rw [heap];exact tailRead state.roots.leftSource)
  have e : (load 2 8 2).exec t=some (t.put 2 (word B.getLast?)) := load_exec (i:=r) rfl (by
    change FingerTree.Code.read s.heap _ _=_
    rw [heap];exact tailRead state.roots.rightSource)
  exact ⟨t.put 2 (word B.getLast?),by simp only [tails,Script.exec,a,b,c,e,Option.bind_some],rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem open_exec (state : Staged m I dir l r A B loc L)
    (heap : s.heap=m.heap) (root : s.reg 9=.ptr dir) (nil_ : s.reg 0=.nil) :
    ∃ t,openEnd.exec s=some t ∧ t.reg 1=Publish.encode loc I.visible.getLast? ∧ Kept s t := by
  obtain ⟨u,boot,first,second,kept⟩ := tail_exec state heap root
  let a := A.getLast?
  let b := B.getLast?
  have uh : u.heap=m.heap := kept.heap.trans heap
  obtain ⟨t,ev,at_,frame⟩ := extreme_exec u a b first second (kept.blank.trans nil_)
    (fun c hc => uh ▸ SourceSplice.Chain.hasPayload state.roots.leftSource.cells (List.mem_of_mem_getLast? hc))
    (fun c hc => uh ▸ SourceSplice.Chain.hasPayload state.roots.rightSource.cells (List.mem_of_mem_getLast? hc))
  let v := lastOf Cell.point a b
  have lm : a.map Cell.point=(UpperChain I.left.toFinset).getLast? := by rw [←state.legal.1,←state.left,List.getLast?_map]
  have rm : b.map Cell.point=(UpperChain I.right.toFinset).getLast? := by rw [←state.legal.2,←state.right,List.getLast?_map]
  have projected (x y : Option Cell) : (lastOf Cell.point x y).map Cell.point=lastOf id (x.map Cell.point) (y.map Cell.point) := by
    cases x <;> cases y <;> simp [lastOf];split <;> rfl
  have agree : v.map Cell.point=I.visible.getLast? := by rw [show v=lastOf Cell.point a b from rfl,projected,lm,rm,centerLast];rfl
  have either {x y : Option Cell} {q : Cell} (m : q∈lastOf Cell.point x y) : q∈x ∨ q∈y := by
    cases x <;> cases y <;> simp [lastOf] at m ⊢ <;> grind
  have mem (c) (hc : c∈v) : c∈A++B := List.mem_append.mpr ((either hc).imp List.mem_of_mem_getLast? List.mem_of_mem_getLast?)
  have preserve : Kept s t := ⟨frame.heap.trans kept.heap,frame.blank.trans kept.blank,
    frame.lo.trans kept.lo,frame.hi.trans kept.hi⟩
  have null : t.reg 0=.nil := preserve.blank.trans nil_
  simp only [openEnd,Script.exec,boot,Option.bind_some,ev]
  change t.reg 1=word v at at_
  cases eq : v with
  | none =>
    have zero : t.reg 1=.nil := by simpa [eq,word] using at_
    exact ⟨t,by simp [Comparison.target,zero,null],by simp [←agree,eq,Publish.encode,zero],preserve⟩
  | some c =>
    have cur : t.reg 1=.ptr c.addr := by simpa [eq,word] using at_
    have link := (state.stable.rows _ (List.mem_map_of_mem (mem c eq))).1
    have hit := load_exec (s:=t) (j:=1) (f:=2) (x:=.ptr (loc c.point)) cur
      (by rw [preserve.heap,heap];exact link)
    exact ⟨t.put 1 (.ptr (loc c.point)),by simp [Comparison.target,cur,null,hit],
      by simp [←agree,eq,Publish.encode,Store.put],preserve.heap,preserve.blank,preserve.lo,preserve.hi⟩

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
