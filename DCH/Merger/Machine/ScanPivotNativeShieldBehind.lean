module

public import DCH.Merger.Machine.ScanPivotNativeShieldOrientation
import Mathlib.Tactic

/-! Checking whether the left guard falls within a stored supporting interval, including the self pointer sentinel. -/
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

namespace Zig.Shield
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

structure Site (s : Local) (loc : Point → ℕ) (left : List Point) (y : Point) (w : Memory)
    (i dir : ℕ) : Prop where
  heap : s.heap=w.heap
  arg : s.reg 0=.ptr i
  next : s.reg 4=.ptr (loc y)
  prev : s.reg 5=Publish.encode loc left.getLast?
  zero : s.reg 6=.nil
  root : s.reg 9=.ptr dir

theorem Site.keep (valid : Site s loc left y w i dir) (f : Fixed s t) :
    Site t loc left y w i dir :=
  ⟨f.heap.trans valid.heap,f.arg.trans valid.arg,f.next.trans valid.next,f.prev.trans valid.prev,
    f.zero.trans valid.zero,f.root.trans valid.root⟩

variable {reg : Fin 10}

def behind (reg : Fin 10) : Small := .branch (.equal 5 6) no
  (.seq (Tangent.pair 5 reg false) (.branch (.less 2 3) no yes))

theorem behind_exec (st : Staged w I dir l r A B loc I.visible)
    (cut : I.visible=left++p::y::right) (args : Site s loc left y w i dir)
    (pos : s.reg reg=.ptr (loc x)) (outside : reg≠2) (live : x∈I.points) :
    Checks (behind reg) s (Behind left.getLast? x) := by
  have flag : (Comparison.equal 5 6).target s=some (decide (left.getLast?=none)) := by
    rw [Comparison.target,args.zero,args.prev]
    cases left.getLast? <;> simp [Publish.encode]
  refine cond flag (fun miss => decline args.arg (by simp [Behind,miss])) ?_
  intro hit
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hit
  have m := upperVertices_subset _ ((prev_iff cut).mp hb).1
  have rec_ : s.reg 5=.ptr (loc b) := by rw [args.prev,hb];rfl
  have run := Tangent.pair_exec (args.heap ▸ Tangent.fields st m)
    (args.heap ▸ Tangent.fields st live) rec_ pos outside false
  have test : (Comparison.less 2 3).target (Tangent.pairOut s b x false)=some (decide (b.1<x.1)) := rfl
  refine Checks.then_do run (fixed_pair ..) (cond test ?_ ?_)
  · intro h
    exact decline ((fixed_pair ..).arg.trans args.arg) (by simp [Behind,hb,h.not_ge])
  · intro h
    exact accept (by simp [Behind,hb,le_of_not_gt h])

def readCone : Small := ops [.assignment (.copy 7 8),.assignment (.copy 4 7)]
def memo : Small := .seq (load 4 7 7) (.branch (.equal 7 6) no
  (.branch (.equal 7 4) yes (.seq (Tangent.pair 4 7 false)
    (.branch (.less 2 3) no (.seq readCone screen)))))

theorem memo_exec (st : Staged w I dir l r A B loc I.visible)
    (cut : I.visible=left++p::y::right) (args : Site s loc left y w i dir)
    (law : Law I f) (tab : Table w.heap I loc f) :
    Checks memo s (ReadyRay f left.getLast? y) := by
  have hy := upperVertices_subset _ (mem_upperChain.mp
    (advance_guard cut (show y∈(y::right).head? from rfl)).1)
  let t := s.put 7 (Publish.encode loc (f y))
  have init : (load 4 7 7).exec s=some t := load_exec args.next (args.heap ▸ tab.row _ hy)
  have f₀ : Fixed s t := fixed7 ..
  have flag : (Comparison.equal 7 6).target t=some (decide (f y=none)) := by
    rw [Comparison.target,f₀.zero,args.zero,show t.reg 7=Publish.encode loc (f y) from rfl]
    cases f y <;> simp [Publish.encode]
  refine Checks.then_do init f₀ (cond flag (fun h => decline (f₀.arg.trans args.arg)
    (by simp [ReadyRay,h])) ?_)
  intro h
  obtain ⟨x,pos⟩ := Option.ne_none_iff_exists'.mp h
  have hx := (law.close y hy x pos).1
  have handle : t.reg 7=.ptr (loc x) := by simp [t,Store.put,pos,Publish.encode]
  have eq : loc x=loc y ↔ x=y := ⟨tab.keys hx hy,fun e => e ▸ rfl⟩
  have check : (Comparison.equal 7 4).target t=some (decide (x=y)) := by
    simp [Comparison.target,handle,f₀.next,args.next,eq]
  refine cond check (fun h => accept (by simp [ReadyRay,pos,h])) ?_
  intro ne
  have main : ReadyRay f left.getLast? y ↔ x.1≤y.1 ∧ Screen left.getLast? y x := by
    constructor
    · rintro ⟨a,h,le,choice⟩
      obtain rfl : a=x := Option.some.inj ((show f y=some a from h).symm.trans pos)
      exact ⟨le,choice.resolve_left ne⟩
    · exact fun h => ⟨_,pos,h.1,.inr h.2⟩
  rw [main]
  let a := Tangent.pairOut t y x false
  have atT := args.keep f₀
  have ev : (Tangent.pair 4 7 false).exec t=some a :=
    Tangent.pair_exec (atT.heap ▸ Tangent.fields st hy) (atT.heap ▸ Tangent.fields st hx)
      atT.next handle (by decide) false
  have flag : (Comparison.less 2 3).target a=some (decide (y.1<x.1)) := rfl
  refine Checks.then_do ev (fixed_pair ..) (cond flag (fun h => decline atT.arg (fun k => h.not_ge k.1)) ?_)
  intro h
  let v := (a.put 8 (a.reg 7)).put 7 (a.reg 4)
  have read : readCone.exec a=some v := rfl
  have w_ : Fixed a v := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact Checks.then_do read w_ ((screen_exec (s:=v) st cut atT.heap atT.arg atT.prev atT.zero
    atT.next handle hy hx).iff (by simp [le_of_not_gt h]))

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
