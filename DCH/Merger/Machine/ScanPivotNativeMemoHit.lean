module

public import DCH.Merger.Machine.ScanPivotNativeMemoEnroll
import Mathlib.Tactic

/-! A constant-time lookup distinguishes a forward reference from a usable left contact, including the self-link encoding an empty range. -/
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

namespace Zig.Memo
open March Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool}

variable {f : Mate}

def Active (f : Mate) (y : Point) := ∃x∈f y,x.1≤y.1

structure Hit (J : Inputs) (g : Bool) (y : Point) (f : Mate) (P : List Point) : Prop where
  read : f y=some (target P y)
  contact : Head J g y P

theorem find (live : Law J f) (site : Slice J left arc right g R Q y) (hit : Active f y) :
    ∃P,Hit J g y f P := by
  obtain ⟨x,m,le⟩ := hit
  obtain ⟨b,a,c⟩ := live.cap _ (upperVertices_subset _ (mem_upperChain.mp site.visible)) _ m le
  have same := unique_owner site.dis a site.own_y
  have eq : b=g := by simpa using same
  subst b
  rcases c with ⟨rfl,off⟩|⟨mx,cap⟩
  · exact ⟨[],m,⟨_,rfl⟩,off⟩
  obtain ⟨pre,post,cut⟩ := List.append_of_mem mx
  exact ⟨pre++[x],by simpa [target] using (show f y=some x from m),
    ⟨post,by simpa using cut⟩,by simpa using cap⟩

theorem Hit.active (a : Hit J g y f P) (own : y∈J.side (!g)) : Active f y :=
  ⟨_,a.read,(a.contact.directed own).le⟩

def probePair : Small := .seq (load 1 7 7)
  (.branch (.equal 7 0) yes (.branch (.equal 7 1)
    (.seq (assign (.clear 4)) no)
    (.seq (Tangent.pair 7 1 false) (.branch (.less 2 3) (.seq (assign (.copy 7 4)) no) yes))))

theorem hold (s : Local) (z : Word) : Stayed s (s.put 7 z) := ⟨rfl,rfl,rfl⟩

theorem got (tab : Table s.heap J loc f) (site : Slice J left arc right g R Q y)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (arg : Zig.Args s loc left R y) (a : Hit J g y f P) :
    ∃t,probePair.exec s=some t ∧ t.heap=s.heap ∧ Stayed s t ∧ Zig.Args t loc left P y ∧ t.reg 2=t.reg 1 := by
  let x := target P y
  let b := s.put 7 (.ptr (loc x))
  have hy := upperVertices_subset _ (mem_upperChain.mp site.visible)
  have link : FingerTree.Code.read s.heap (loc y) 7=some (.ptr (loc x)) := by
    rw [tab.row _ hy,a.read];rfl
  have pre : (load 1 7 7).exec s=some b := load_exec arg.cur link
  have zero : b.reg 0=.nil := arg.zero
  have cur : b.reg 1=.ptr (loc y) := arg.cur
  have ref : b.reg 7=.ptr (loc x) := rfl
  have on : (Comparison.equal 7 0).target b=some false := by simp [Comparison.target,ref,zero]
  have head_ := a.contact
  cases eq : P.getLast? with
  | none =>
    have same : x=y := by simp [x,target,eq]
    have check : (Comparison.equal 7 1).target b=some true := by simp [Comparison.target,ref,cur,same]
    let t := (b.put 4 .nil).put 2 (b.reg 1)
    refine ⟨t,?_,rfl,⟨rfl,rfl,rfl⟩,⟨zero,cur,by rw [eq];rfl,arg.base⟩,rfl⟩
    simp only [probePair,Script.exec,pre,Option.bind_some,on,Bool.false_eq_true,↓reduceIte,check]
    rfl
  | some z =>
    have same : x=z := by simp [x,target,eq]
    have hx : x∈J.points := Tangent.side_subset _ g (List.mem_toFinset.mpr
      (head_.members (same ▸ List.mem_of_getLast? eq)))
    have cap := head_.cap
    rw [eq,←same] at cap
    have ne : loc x≠loc y := fun e => cap.1.ne (congrArg Prod.fst (tab.keys hx hy e))
    have check : (Comparison.equal 7 1).target b=some false := by simp [Comparison.target,ref,cur,ne]
    let c := Tangent.pairOut b x y false
    have step : (Tangent.pair 7 1 false).exec b=some c :=
      Tangent.pair_exec (s:=b) (heap ▸ Tangent.fields st hx : Tangent.At s.heap (loc x) x)
        (heap ▸ Tangent.fields st hy) ref cur (by decide) _
    have flag : (Comparison.less 2 3).target c=some true := by
      exact congrArg some (decide_eq_true cap.1)
    let t := (c.put 4 (c.reg 7)).put 2 (c.reg 1)
    refine ⟨t,?_,rfl,⟨rfl,rfl,rfl⟩,⟨zero,cur,by rw [eq,←same];rfl,arg.base⟩,rfl⟩
    simp only [probePair,Script.exec,pre,Option.bind_some,on,Bool.false_eq_true,↓reduceIte,check,step,flag]
    rfl

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
