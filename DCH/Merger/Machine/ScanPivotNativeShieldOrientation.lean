module

public import DCH.Merger.Machine.ScanPivotNativeShieldFlags
import Mathlib.Tactic

/-! Probe the extension of the supporting ray through the left guard. The two products fit the available scratch registers by reusing the contact register. -/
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

def bend : Small :=
  .seq (Tangent.diff 8 5 6 true)
    (.seq (Tangent.diff 7 8 2 false)
    (.seq (assign (.arithmetic .mul 6 2 6))
    (.seq (Tangent.diff 7 8 7 true)
    (.seq (Tangent.diff 8 5 2 false)
    (.seq (assign (.arithmetic .mul 7 2 7))
    (ops [.assignment (.copy 6 2),.assignment (.clear 6)]))))))

def screen : Small := .branch (.equal 5 6) no (.seq bend (.branch (.less 7 2) no yes))

theorem bend_exec (zero : s.reg 6=.nil) (l : s.reg 5=.ptr (loc b))
    (high : s.reg 7=.ptr (loc u)) (contact : s.reg 8=.ptr (loc x))
    (lo : Tangent.At s.heap (loc b) b) (hi : Tangent.At s.heap (loc u) u)
    (m : Tangent.At s.heap (loc x) x) :
    ∃t,bend.exec s=some t ∧ Fixed s t ∧
      (Comparison.less 7 2).target t=some (decide (Scan.strictTurn b x u)) := by
  let a := Tangent.diffOut s x b 6 true
  let c := Tangent.diffOut a u x 2 false
  let e := c.put 6 (.scalar ((x.2-b.2)*(u.1-x.1)))
  let v := Tangent.diffOut e u x 7 true
  let q := Tangent.diffOut v x b 2 false
  let r := q.put 7 (.scalar ((u.2-x.2)*(x.1-b.1)))
  let t := (r.put 2 (r.reg 6)).put 6 .nil
  have sa : (Tangent.diff 8 5 6 true).exec s=some a :=
    Tangent.diff_exec m lo contact l (by decide) _ _
  have ac : (Tangent.diff 7 8 2 false).exec a=some c :=
    Tangent.diff_exec (s:=a) (i:=7) (j:=8) hi m high contact (by decide) _ _
  have ce : (assign (.arithmetic .mul 6 2 6) : Small).exec c=some e := rfl
  have ev : (Tangent.diff 7 8 7 true).exec e=some v :=
    Tangent.diff_exec (s:=e) (i:=7) (j:=8) hi m high contact (by decide) _ _
  have vq : (Tangent.diff 8 5 2 false).exec v=some q :=
    Tangent.diff_exec (s:=v) (i:=8) (j:=5) m lo contact l (by decide) _ _
  have qr : (assign (.arithmetic .mul 7 2 7) : Small).exec q=some r := rfl
  refine ⟨t,?_,⟨rfl,rfl,rfl,rfl,rfl,zero.symm,rfl⟩,?_⟩
  · simp only [bend,Script.exec,sa,ac,ce,ev,vq,qr,Option.bind_some]
    rfl
  · change (do
      let .scalar a := Word.scalar ((u.2-x.2)*(x.1-b.1)) | none
      let .scalar c := Word.scalar ((x.2-b.2)*(u.1-x.1)) | none
      return decide (a<c))=_
    simp [Scan.strictTurn]

theorem screen_exec (st : Staged w I dir l r A B loc I.visible)
    (cut : I.visible=left++p::y::right) (heap : s.heap=w.heap)
    (arg : s.reg 0=.ptr i) (prev : s.reg 5=Publish.encode loc left.getLast?)
    (zero : s.reg 6=.nil) (high : s.reg 7=.ptr (loc u)) (contact : s.reg 8=.ptr (loc x))
    (hu : u∈I.points) (hx : x∈I.points) : Checks screen s (Screen left.getLast? u x) := by
  have flag : (Comparison.equal 5 6).target s=some (decide (left.getLast?=none)) := by
    rw [Comparison.target,zero,prev]
    cases left.getLast? <;> simp [Publish.encode]
  refine cond flag (fun miss => decline arg (by simp [Screen,miss])) ?_
  intro hit
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hit
  have live := upperVertices_subset _ ((prev_iff cut).mp hb).1
  have pos : s.reg 5=.ptr (loc b) := by rw [prev,hb];rfl
  obtain ⟨t,go,f,cmp⟩ := bend_exec (loc:=loc) zero pos high contact
    (heap ▸ Tangent.fields st live) (heap ▸ Tangent.fields st hu) (heap ▸ Tangent.fields st hx)
  refine Checks.then_do go f (cond cmp ?_ ?_)
  · intro h
    exact decline (f.arg.trans arg) (by simp [Screen,hb,h])
  · intro h
    exact accept ⟨b,hb,h⟩

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
