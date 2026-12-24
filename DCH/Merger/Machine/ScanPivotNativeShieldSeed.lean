module

public import DCH.Merger.Machine.ScanPivotNativeShieldSelect
import Mathlib.Tactic

/-! Run the two initial searches and install their results in independent register pairs. The searches share the original heap. -/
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

def stash (d : Bool) : Wide := ops [.assignment (.copy 1 (Relay.key d)),
  .assignment (.copy 4 (Relay.value d))]

def putEntry (wallet : Wallet) (d : Bool) (e : Entry) : Wallet :=
  fun g => if g=d then e else wallet g

theorem stash_exec (wallet : Wallet) (d : Bool) {e : Entry}
    (cur : s.reg 1=Publish.encode loc (e.map Prod.fst)) (cand : s.reg 4=Publish.encode loc (e.map Prod.snd)) :
    (stash d).exec (Relay.enter s loc wallet)=some (Relay.enter s loc (putEntry wallet d e)) := by
  cases d <;>
    simp only [stash,ops,Script.exec,Atom.exec,Assignment.eval,Option.bind_some,Option.some.injEq] <;>
    refine same_store ?_ rfl <;> intro j <;> fin_cases j <;> first |rfl|exact cur|exact cand

def one (d : Bool) : Routine 14 9 := .seq 0 ((select d).bank 4) ((stash d).code 0)
def seed : Routine 14 9 := .seq 0 (one false) (one true)

theorem one_runs (initial : Stored D dir l r A B I loc s.heap) (off : exclusive I)
    (root : s.reg 9=.ptr dir) (d : Bool) (wallet : Wallet) :
    ∃t e,(one d).Runs (Relay.enter s loc wallet) (Relay.enter t loc (putEntry wallet d e))
      (325+12*I.visible.length+180*(I.side (!d)).length) s.size ∧
      t.heap=s.heap ∧ t.reg 9=.ptr dir ∧ Supplied I d e := by
  obtain ⟨t,e,run,eq,dir_,ok,cur,cand⟩ := select_runs initial off root d
  have act := Routine.seq_runs 0 (Routine.bank_runs _ (book loc wallet) run)
    ((stash d).sound 0 (stash_exec wallet d cur cand)).1
  have size : (Relay.enter t loc wallet).size=s.size :=
    congrArg Finset.card (congrArg Finmap.keys eq)
  exact ⟨t,e,act.mono (by rw [show (stash d).cost=4 by cases d <;> decide];omega) (by omega),eq,dir_,ok⟩

theorem seed_runs (initial : Stored D dir l r A B I loc s.heap) (off : exclusive I)
    (root : s.reg 9=.ptr dir) :
    ∃t wallet,seed.Runs (Relay.enter s loc empty) (Relay.enter t loc wallet)
      (651+204*RimDelete.count I) s.size ∧ t.heap=s.heap ∧ t.reg 9=.ptr dir ∧ Primed I wallet := by
  obtain ⟨a,e,left_,heap,dir_,h⟩ := one_runs initial off root false empty
  obtain ⟨t,g,right_,eq,base,h'⟩ :=
    one_runs (s:=a) (heap ▸ initial) off dir_ true (putEntry empty false e)
  have size : a.size=s.size := congrArg Finset.card (congrArg Finmap.keys heap)
  let wallet := putEntry (putEntry empty false e) true g
  have ready (d) : Supplied I d (wallet d) := by cases d <;> assumption
  refine ⟨t,wallet,(Routine.seq_runs 0 left_ right_).mono ?_ (by omega),eq.trans heap,base,
    (fun d => (ready d).2),?_⟩
  · have seen := RimDelete.visible_count I
    simp [RimDelete.count,Inputs.side] at seen ⊢
    omega
  · intro d y hy
    have pair := (ready d).1.trans hy
    obtain ⟨⟨u,x⟩,entry,same⟩ := Option.map_eq_some_iff.mp pair
    exact ⟨x,show wallet d=some (y,x) by rw [←same];exact entry⟩

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
