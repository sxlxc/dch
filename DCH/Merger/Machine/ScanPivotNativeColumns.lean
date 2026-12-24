module

public import DCH.Merger.Machine.ScanPivotNativePublish
import Mathlib.Tactic

/-! Resolve the rightmost endpoint with two header reads and a lexicographic comparison. The vertical tie uses the higher endpoint. The left public guard remains in register four. -/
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

abbrev Small := Script 10 9

def columns : Small :=
  let left := assign (.copy 1 1)
  let right := assign (.copy 2 1)
  .seq (ops [.read 1 0 3,.read 2 0 6,.read 3 0 7,.read 6 0 8,.read 3 1 3,.read 6 1 6])
    (.branch (.less 7 8) right (.branch (.equal 7 8) (.branch (.less 3 6) right left) left))

def extreme : Small :=
  .branch (.equal 1 0) (assign (.copy 2 1)) (.branch (.equal 2 0) .skip columns)

structure Kept (s t : Local) : Prop where
  heap : t.heap=s.heap
  blank : t.reg 0=s.reg 0
  lo : t.reg 4=s.reg 4
  hi : t.reg 5=s.reg 5

theorem extreme_exec (s : Local) (a b : Option Cell) (la : s.reg 1=word a) (lb : s.reg 2=word b)
    (nil_ : s.reg 0=.nil) (liveA : ∀ c∈a,HasPayload s.heap c) (liveB : ∀ c∈b,HasPayload s.heap c) :
    ∃t,extreme.exec s=some t ∧ t.reg 1=word (lastOf Cell.point a b) ∧ Kept s t := by
  cases a with
  | none =>
    refine ⟨s.put 1 (s.reg 2),?_,?_,rfl,rfl,rfl,rfl⟩
    · simp [extreme,Script.exec,Comparison.target,la,nil_,word,assign,Atom.exec,Assignment.eval]
    · simpa [Store.put,lastOf] using lb
  | some a =>
    cases b with
    | none =>
      refine ⟨s,?_,la,rfl,rfl,rfl,rfl⟩
      simp [extreme,Script.exec,Comparison.target,la,lb,nil_,word]
    | some b =>
      obtain ⟨ah,ar,alk,ax,ay⟩ := liveA a rfl
      obtain ⟨bh,br,blk,bx,by'⟩ := liveB b rfl
      obtain ⟨as_,alook,ap⟩ := fetch ah
      obtain ⟨bs_,blook,bp⟩ := fetch bh
      let t := ((((((s.put 3 (.ptr a.base)).put 6 (.ptr b.base)).put 7 (.scalar a.point.1)).put 8 (.scalar b.point.1)).put 3 (.scalar a.point.2)).put 6 (.scalar b.point.2))
      let u := t.put 1 (if later a.point b.point then .ptr b.addr else .ptr a.addr)
      refine ⟨u,?_,?_,rfl,rfl,rfl,rfl⟩
      · simp only [extreme,columns,Script.exec,Comparison.target,la,lb,nil_,word,Option.map_some,Option.getD_some,
          reduceCtorEq,decide_false,Option.bind_some,Bool.false_eq_true,↓reduceIte]
        by_cases low : a.point.1<b.point.1 <;> by_cases same : a.point.1=b.point.1 <;> by_cases high : a.point.2<b.point.2 <;>
          simp [ops,Script.exec,Atom.exec,assign,Assignment.eval,t,u,Store.put,Function.update,la,lb,word,alook,blook,
            ap,bp,alk,blk,ax,ay,bx,by',later,low,same,high]
      · simp [u,lastOf,word,Store.put];split <;> rfl

theorem load_exec {b j : Fin 10} {f : Fin 9} {x : Word} (base : s.reg b=.ptr i)
    (present : FingerTree.Code.read s.heap i f=some x) :
    (load b f j).exec s=some (s.put j x) := by
  obtain ⟨row,lk,value⟩ := fetch present
  simp [load,Script.exec,Atom.exec,base,lk,value]

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
