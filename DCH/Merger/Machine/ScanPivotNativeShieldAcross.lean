module

public import DCH.Merger.Machine.ScanPivotNativeShieldOutside
import Mathlib.Tactic

/-! Probe a retained contact on either input. No public locator is searched for. The bank gives both addresses and f7 gives a second contact on a miss. -/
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

def bankTest : Small := .branch (.equal 6 7) no
  (.seq (Tangent.pair 7 4 false) (.branch (.less 2 3) no
    (.branch (.equal 7 8) yes screen)))

def probe (d : Bool) : Small := either bankTest
  (either (checkEnd (!d) false) (either (checkEnd (!d) true) memo))

theorem bank_exec (st : Staged w I dir l r A B loc I.visible)
    (cut : I.visible=left++p::y::right) (args : Site s loc left y w i dir)
    (valid : Relay.Valid I wallet) (tab : Table w.heap I loc f)
    (r7 : s.reg 7=Publish.encode loc ((wallet d).map Prod.fst))
    (r8 : s.reg 8=Publish.encode loc ((wallet d).map Prod.snd)) :
    Checks bankTest s (Across wallet d left.getLast? y) := by
  have empty_ : (Comparison.equal 6 7).target s=some (decide (wallet d=none)) := by
    rw [Comparison.target,args.zero,r7]
    cases wallet d <;> simp [Publish.encode]
  refine cond empty_ (fun e => decline args.arg (by simp [Across,e])) ?_
  intro h
  obtain ⟨⟨u,x⟩,hit⟩ := Option.ne_none_iff_exists'.mp h
  have high := valid _ _ _ hit
  have mem := upperVertices_subset _ (mem_upperChain.mp high.1.2)
  have hy := upperVertices_subset _ (mem_upperChain.mp
    (advance_guard cut (show y∈(y::right).head? from rfl)).1)
  have m : s.reg 7=.ptr (loc u) := by rw [r7,hit];rfl
  have n : s.reg 8=.ptr (loc x) := by rw [r8,hit];rfl
  have run := Tangent.pair_exec (args.heap ▸ Tangent.fields st mem)
    (args.heap ▸ Tangent.fields st hy) m args.next (by decide) false
  let t := Tangent.pairOut s u y false
  have test : (Comparison.less 2 3).target t=some (decide (u.1<y.1)) := rfl
  have equal : loc u=loc x ↔ x=u := ⟨fun e => tab.keys high.2.2 mem e.symm,fun e => e ▸ rfl⟩
  have same : (Comparison.equal 7 8).target t=some (decide (x=u)) := by
    simp [Comparison.target,show t.reg 7=.ptr (loc u) from m,
      show t.reg 8=.ptr (loc x) from n,equal]
  have iff_ : Across wallet d left.getLast? y ↔ Spans left.getLast? y u x := by
    constructor
    · rintro ⟨a,b,eq,h⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (eq.symm.trans hit))
      exact h
    · intro h;exact ⟨u,x,hit,h⟩
  rw [iff_]
  refine Checks.then_do run (fixed_pair ..) (cond test ?_ ?_)
  · intro h
    exact decline ((fixed_pair ..).arg.trans args.arg) (by simp [Spans,h.not_ge])
  · intro h
    have le := le_of_not_gt h
    refine cond same (fun e => accept (by simp [Spans,le,e])) ?_
    intro ne
    exact (screen_exec (s:=t) st cut args.heap args.arg args.prev args.zero m n mem
      high.2.2).iff (by simp [Spans,le,ne])

theorem probe_exec (st : Staged w I dir l r A B loc I.visible)
    (cut : I.visible=left++p::y::right) (side : y∈I.side d)
    (args : Site s loc left y w i dir)
    (valid : Relay.Valid I wallet) (law : Law I f) (tab : Table w.heap I loc f)
    (r7 : s.reg 7=Publish.encode loc ((wallet d).map Prod.fst))
    (r8 : s.reg 8=Publish.encode loc ((wallet d).map Prod.snd)) :
    Checks (probe d) s (Enable I d left (y::right) f wallet) := by
  have run := combine args.zero (bank_exec st cut args valid tab r7 r8) (fun t f₁ =>
    combine (args.keep f₁).zero (outside_exec st cut (args.keep f₁) (!d) false) (fun v f₂ =>
      combine ((args.keep f₁).keep f₂).zero (outside_exec st cut ((args.keep f₁).keep f₂) (!d) true)
        (fun _ f₃ => memo_exec st cut (((args.keep f₁).keep f₂).keep f₃) law tab)))
  exact run.iff (by simp [Enable,side,Outside,endpoint,sideOk,or_assoc,or_comm])

def grab (d : Bool) : Wide := ops [.assignment (.copy (Relay.key d) 7),
  .assignment (.copy (Relay.value d) 8)]
def loaded (s : Local) (loc : Point → ℕ) (wallet : Wallet) (d : Bool) : Local :=
  (s.put 7 (Publish.encode loc ((wallet d).map Prod.fst))).put 8 (Publish.encode loc ((wallet d).map Prod.snd))

theorem grab_exec (s : Local) (loc : Point→ℕ) (wallet : Wallet) (d : Bool) :
    (grab d).exec (Relay.enter s loc wallet)=some (Relay.enter (loaded s loc wallet d) loc wallet) := by
  cases d <;>
    simp only [grab,ops,Script.exec,Atom.exec,Assignment.eval,Option.bind_some,Option.some.injEq] <;>
    refine same_store ?_ rfl <;> intro j <;> fin_cases j <;> rfl

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
