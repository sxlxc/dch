module

public import DCH.Merger.Machine.ScanPivotNativeStrideTest
import Mathlib.Tactic

/-! Swap the pivot register and the bank key at constant cost, so the old contact search can run unmodified. -/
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

namespace Zig.Stride
open March Memo Trim Glide Region Anchor Relay
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet new_ : Wallet}

def loadKey (d : Bool) : Wide := assign (.copy (key d) 5)

theorem loadKey_exec (s : Local) (loc : Point→ℕ) (wallet : Wallet) (d : Bool) :
    (loadKey d).exec (Relay.enter s loc wallet)=
      some (Relay.enter (s.put 5 (Publish.encode loc ((wallet d).map Prod.fst))) loc wallet) := by
  simp only [loadKey,assign,Script.exec,Atom.exec,Assignment.eval,Option.some.injEq]
  refine same_store ?_ rfl
  intro i
  cases d <;> fin_cases i <;> rfl

def exchange (d : Bool) : Wide := ops [.assignment (.copy 0 5),
  .assignment (.copy (key d) 0),.assignment (.copy 5 (key d))]

def changed (s : Local) (loc : Point→ℕ) (u : Point) : Local :=
  (s.put 5 (s.reg 0)).put 0 (.ptr (loc u))

theorem exchange_exec (hit : wallet d=some (u,x)) (arg : s.reg 0=.ptr (loc p)) :
    (exchange d).exec (Relay.enter s loc wallet)=
      some (Relay.enter (changed s loc u) loc (renew wallet d p x)) := by
  simp only [exchange,ops,Script.exec,Atom.exec,Assignment.eval,Option.bind_some,Option.some.injEq]
  refine same_store ?_ rfl
  intro i
  cases d <;> fin_cases i <;> first |rfl|exact arg|simp only [Relay.enter,Store.extend,book,hit];rfl

theorem undo_exec (hit : wallet d=some (u,x)) (arg : s.reg 0=.ptr (loc u)) :
    (exchange d).exec (Relay.enter s loc (renew wallet d p x))=
      some (Relay.enter (changed s loc p) loc wallet) := by
  have eq : renew (renew wallet d p x) d u x=wallet := by
    funext g
    by_cases h : g=d <;> simp [renew,h,hit]
  have step := exchange_exec (d:=d) (u:=p) (x:=x)
    (show renew wallet d p x d=some (p,x) by simp [renew]) arg
  rw [eq] at step
  exact step

def leap (d : Bool) : Routine 14 9 :=
  .seq 0 ((exchange d).code 0) (.seq 0 ((Glide.commit (!d)).bank 4) ((exchange d).code 0))

theorem leap_runs (st : Staged w I dir l r A B loc seen) (heap : s.heap=w.heap)
    (law : Law I f) (tab : Table s.heap I loc f)
    (arg : s.reg 0=.ptr (loc p)) (root : s.reg 9=.ptr dir) (next_ : s.reg 4=.ptr (loc y))
    (hit : wallet d=some (u,x)) (hu : u∈I.visible) (hy : y∈I.visible)
    (init : Start (I.side (!d)) f u y)
    (path : Glide.Route I (!d) y (cursor f u y (I.side (!d))) R j) :
    ∃t,(leap d).Runs (Relay.enter s loc wallet) (Relay.enter t loc wallet) (334+150*j) s.size ∧
      Installed s t I loc (enroll f (target R y) y) := by
  have first := ((exchange d).sound 0 (exchange_exec hit arg)).1
  obtain ⟨b,body,out⟩ := Glide.commit_runs (s:=changed s loc u) st heap law tab rfl root next_ hu hy init path
  have last := ((exchange d).sound 0 (undo_exec (p:=p) hit (out.pivot_.trans rfl))).1
  have act := Routine.seq_runs 0 first
    (Routine.seq_runs 0 (Routine.bank_runs _ (book loc (renew wallet d p x)) body) last)
  have fee : (exchange d).cost=6 := by cases d <;> decide
  have end_ : b.size=s.size := congrArg Finset.card out.frame.size
  refine ⟨_,act.mono (by omega) ?_,arg.symm,out.packet,out.root,out.frame,out.table⟩
  change max s.size (max s.size b.size)≤s.size
  simp [end_]

end Zig.Stride

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
