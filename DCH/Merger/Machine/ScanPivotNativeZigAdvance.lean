module

public import DCH.Merger.Machine.ScanPivotNativeZigWire
import Mathlib.Tactic

/-! One comparison round either removes a hidden candidate or commits the exact incoming bridge for the rightmost unprocessed endpoint. The machine exchanges cursors only on a change of source. -/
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

def discard : Small := ops [.assignment (.copy 7 4),.assignment (.clear 2)]
def exchange : Small := .seq (.atom (.write 1 5 4))
  (ops [.assignment (.copy 4 1),.assignment (.copy 7 4),.assignment (.clear 2)])
def advance : Small := .seq (.atom (.write 1 5 0))
  (ops [.assignment (.copy 7 1),.assignment (.clear 2)])
def compete : Small := .seq contest (.branch (.equal 2 0) advance exchange)
def round : Small := .seq probe (.branch (.equal 2 0) compete discard)

theorem discard_exec (site : Slice J left arc right d (P++[x]) Q y)
    (bad : ¬Good left.getLast? P.getLast? x y)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap) (arg : Args s loc left (P++[x]) y) :
    ∃t,round.exec s=some t ∧ Stayed s t ∧ t.heap=s.heap ∧ Args t loc left P y ∧ t.reg 2=.nil := by
  obtain ⟨b,go,f,atB,prev,flag⟩ := probe_exec site st heap arg
  let t := (b.put 4 (b.reg 7)).put 2 .nil
  have test : (Comparison.equal 2 0).target b=some false := by simp [Comparison.target,flag,atB.zero,bad]
  have move : discard.exec b=some t := rfl
  refine ⟨t,?_,(stayed f).trans ⟨rfl,rfl,rfl⟩,f.heap,⟨atB.zero,atB.cur,prev,atB.base⟩,rfl⟩
  simp only [round,Script.exec,go,Option.bind_some,test,Bool.false_eq_true,↓reduceIte,move]

theorem compete_exec (site : Slice J left arc right d (P++[x]) Q y)
    (check : Good left.getLast? P.getLast? x y)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap) (arg : Args s loc left (P++[x]) y) :
    ∃u,Tangent.Frame s u ∧ Args u loc left (P++[x]) y ∧ u.reg 7=Publish.encode loc Q.getLast? ∧
      (u.reg 2=.nil ↔ Move x y Q.getLast?) ∧
      round.exec s=(.branch (.equal 2 0) advance exchange : Small).exec u := by
  obtain ⟨b,go,f,atB,_,flag⟩ := probe_exec site st heap arg
  obtain ⟨u,stay,g,atU,prev,ok⟩ := contest_exec site st (f.heap.trans heap) atB
  have test : (Comparison.equal 2 0).target b=some true := by simp [Comparison.target,flag,atB.zero,check]
  exact ⟨u,f.trans g,atU,prev,ok,by simp only [round,Script.exec,go,Option.bind_some,test,
    ↓reduceIte,compete,stay]⟩

theorem exchange_exec (site : Slice J left (arc++[x]) right d (P++[x]) Q y)
    (check : Good left.getLast? P.getLast? x y) (stable : ¬ Move x y Q.getLast?)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap) (arg : Args s loc left (P++[x]) y) :
    ∃t,round.exec s=some t ∧ Stayed s t ∧ Wired w.heap t.heap J loc [y] ∧ Args t loc left Q x ∧
      t.reg 2=.nil := by
  obtain ⟨b,f,atB,cand,flag,go⟩ := compete_exec site check st heap arg
  have test : (Comparison.equal 2 0).target b=some false := by simp [Comparison.target,flag,atB.zero,stable]
  have cur : b.reg 4=.ptr (loc x) := by simpa [Publish.encode] using atB.cand
  have outcome := exchange_word site.dis site.own_y (site.candidates x (by simp))
  have href : b.heap=w.heap := f.heap.trans heap
  obtain ⟨k,written,wired⟩ := edge_exec (left:=left++arc) (right:=right) (idx:=4) (q:=x)
    st href (by simpa using site.cut) atB.cur (by rw [outcome];exact cur)
  let m : Local := {b with heap:=k}
  let t := ((m.put 1 (m.reg 4)).put 4 (m.reg 7)).put 2 .nil
  refine ⟨t,?_,(stayed f).trans ⟨rfl,rfl,rfl⟩,href ▸ wired,⟨atB.zero,cur,cand,atB.base⟩,rfl⟩
  rw [go]
  simp only [Script.exec,test,Option.bind_some,Bool.false_eq_true,↓reduceIte,exchange]
  rw [show (Atom.write 1 5 4).exec b=some m from written]
  rfl

theorem advance_exec (site : Slice J left (arc++[q]) right d (P++[x]) (Q++[q]) y)
    (check : Good left.getLast? P.getLast? x y) (wins : Beats x q y)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap) (arg : Args s loc left (P++[x]) y) :
    ∃t,round.exec s=some t ∧ Stayed s t ∧ Wired w.heap t.heap J loc [y] ∧
      Args t loc left (P++[x]) q ∧ t.reg 2=.nil := by
  obtain ⟨b,f,atB,cand,flag,go⟩ := compete_exec site check st heap arg
  have move : Move x y (Q++[q]).getLast? := ⟨q,by simp,wins⟩
  have test : (Comparison.equal 2 0).target b=some true := by simp [Comparison.target,flag.mpr move,atB.zero]
  have cur : b.reg 7=.ptr (loc q) := by simpa [Publish.encode] using cand
  have outcome := advance_word site.dis site.own_y site.take_own.own_y
  have href : b.heap=w.heap := f.heap.trans heap
  obtain ⟨k,written,wired⟩ := edge_exec (left:=left++arc) (right:=right) (idx:=0) (q:=q)
    st href (by simpa using site.cut) atB.cur (by rw [outcome];exact atB.zero)
  let m : Local := {b with heap:=k}
  let t := (m.put 1 (m.reg 7)).put 2 .nil
  refine ⟨t,?_,(stayed f).trans ⟨rfl,rfl,rfl⟩,href ▸ wired,⟨atB.zero,cur,atB.cand,atB.base⟩,rfl⟩
  rw [go]
  simp only [Script.exec,test,Option.bind_some,↓reduceIte,advance]
  rw [show (Atom.write 1 5 0).exec b=some m from written]
  rfl

end Zig

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
