module

public import DCH.Merger.Machine.ScanPivotNativeGlideRoute
import Mathlib.Tactic

/-! Read the old pivot and new guard caches in order and prefer a surviving guard entry. -/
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

def prefer (r : Fin 10) : Small := .seq (load r 7 7) (.branch (.equal 7 0) .skip
  (.seq (Tangent.pair 7 r false) (.branch (.less 2 3) (assign (.copy 7 4)) .skip)))

theorem prefer_exec {src : Fin 10} (st : Staged w I dir l r A B loc seen) (heap : s.heap=w.heap)
    (law : Law I f) (tab : Table s.heap I loc f)
    (arg : State s loc p y edge) (hz : z∈I.points) (ref : s.reg src=.ptr (loc z))
    (ne : src≠7) (ok : src≠2) :
    ∃t,(prefer src).exec s=some t ∧ t.heap=s.heap ∧ Stayed s t ∧
      State t loc p y (prior f z <|> edge) := by
  let b := s.put 7 (Publish.encode loc (f z))
  have first : (load src 7 7).exec s=some b := load_exec ref (tab.row _ hz)
  cases eq : f z with
  | none =>
    have test : (Comparison.equal 7 0).target b=some true := by
      simp [Comparison.target,b,Store.put,eq,Publish.encode,arg.zero]
    exact ⟨b,by simp [prefer,Script.exec,first,test],rfl,⟨rfl,rfl,rfl⟩,arg.zero,arg.cur,
      by simp [prior,eq];exact arg.tip,arg.base⟩
  | some x =>
    have at_ : b.reg 7=.ptr (loc x) := by simp [b,Store.put,eq,Publish.encode]
    have ptr : b.reg src=.ptr (loc z) := by simp [b,Store.put,ne,ref]
    have zero : b.reg 0=.nil := arg.zero
    have test : (Comparison.equal 7 0).target b=some false := by simp [Comparison.target,at_,zero]
    have hx := (law.close _ hz _ eq).1
    let c := Tangent.pairOut b x z false
    have compare_ : (Tangent.pair 7 src false).exec b=some c :=
      Tangent.pair_exec (s:=b) (heap ▸ Tangent.fields st hx : Tangent.At s.heap (loc x) x)
        (heap ▸ Tangent.fields st hz) at_ ptr ok _
    have flag : (Comparison.less 2 3).target c=some (decide (x.1<z.1)) := rfl
    by_cases lt : x.1<z.1
    · refine ⟨c.put 4 (c.reg 7),?_,rfl,⟨rfl,rfl,rfl⟩,arg.zero,arg.cur,?_,arg.base⟩
      · simp only [prefer,Script.exec,first,Option.bind_some,test,Bool.false_eq_true,↓reduceIte,
          compare_,flag,decide_eq_true lt];rfl
      · simp only [prior,eq,Option.filter,decide_eq_true lt,↓reduceIte]
        exact at_
    · refine ⟨c,?_,rfl,⟨rfl,rfl,rfl⟩,arg.zero,arg.cur,?_,arg.base⟩
      · simp [prefer,Script.exec,first,test,compare_,flag,lt]
      · simp [prior,eq,Option.filter,lt];exact arg.tip

def stage : Small := ops [.assignment (.copy 0 5),.assignment (.clear 0)]
def pack : Small := ops [.assignment (.copy 1 9),.assignment (.copy 4 1),.assignment (.copy 7 4)]
def seed (g : Bool) : Small :=
  .seq stage (.seq (follow 9 g) (.seq pack (.seq (prefer 5) (prefer 1))))

theorem seed_exec (g : Bool) (st : Staged w I dir l r A B loc seen) (heap : s.heap=w.heap)
    (law : Law I f) (tab : Table s.heap I loc f) (hp : p∈I.points) (hy : y∈I.points)
    (arg : s.reg 0=.ptr (loc p)) (root : s.reg 9=.ptr dir) (next_ : s.reg 4=.ptr (loc y)) :
    ∃t,(seed g).exec s=some t ∧ t.heap=s.heap ∧ t.reg 9=s.reg 1 ∧
      State t loc p y (cursor f p y (I.side g)) := by
  let a := (s.put 5 (s.reg 0)).put 0 .nil
  let b := a.put 7 (Publish.encode loc (I.side g).head?)
  let c := ((b.put 9 (b.reg 1)).put 1 (b.reg 4)).put 4 (b.reg 7)
  have ev : stage.exec s=some a := rfl
  have go : (follow 9 g).exec a=some b := follow_start g st heap root rfl
  have put : pack.exec b=some c := rfl
  have init : State c loc p y (I.side g).head? := ⟨rfl,next_,rfl,arg⟩
  obtain ⟨m,cmp,eq,keep,at_⟩ := prefer_exec (s:=c) st heap law tab init hp init.base (by decide) (by decide)
  obtain ⟨t,cmp',eq',stay,end_⟩ := prefer_exec st (eq.trans heap) law (eq ▸ tab)
    at_ hy at_.cur (by decide) (by decide)
  refine ⟨t,?_,eq'.trans eq,?_,?_⟩
  · simp only [seed,Script.exec,ev,go,put,cmp,cmp',Option.bind_some]
  · exact stay.far_.trans keep.far_
  · unfold cursor
    exact end_

end Zig.Glide

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
