module

public import DCH.Merger.Machine.ScanPivotNativeReboundBudget
import Mathlib.Tactic

/-! When the edited list reaches its stop marker, the PM repositions the opposite probe by a forward walk from the surviving guard. -/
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

namespace Zig.Rebound
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

def setup : Small := ops [.assignment (.copy 5 4),.assignment (.clear 2)]
def resume : Routine 10 9 := .seq 0 ((assign (.clear 2)).code 0)
  (.seq 0 Trim.search ((assign (.copy 1 2)).code 0))
def recover (g : Bool) : Routine 10 9 :=
  .seq 0 (setup.code 0) (.seq 0 (Glide.seekAhead g) resume)

theorem recover_runs (site : Slice J left arc right g P Q y)
    (tag : Stop J arc P Q barrier) (mark : Q.getLast?=barrier)
    (low : left.getLast?=some b) (owned : b∈J.side g)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (m : Marker w.heap dir loc barrier) (blank : Blank w.heap loc arc) (arg : Zig.Args s loc left P y) :
    ∃t,(recover g).Runs s t (880+470*arc.length) s.size ∧ Wired w.heap t.heap J loc (arc++[y]) ∧
      Stayed s t ∧ t.reg 1=Publish.encode loc (arc++[y]).head? ∧ t.reg 2≠.nil := by
  have single := one site tag mark
  obtain ⟨_,_,cut⟩ := List.append_of_mem owned
  obtain ⟨R,j,path⟩ := Glide.climb (y:=y) cut
  obtain ⟨best,bound⟩ := cost site single low owned path
  obtain ⟨x,last⟩ := Handoff.endpoint path
  obtain ⟨T,rfl⟩ := List.getLast?_eq_some_iff.mp last
  have next : Slice J left arc right g (T++[x]) Q y :=
    ⟨site.ok,site.dis,site.cut,site.own,best.part,fun _ h o => best.covers site h o⟩
  have stop : Stop J arc (T++[x]) Q barrier :=
    fun z h => ⟨List.mem_append_right _ (List.mem_of_getLast? (mark.trans h)),(tag _ h).2⟩
  obtain ⟨skip,walk⟩ := trail next
  have budget := short site single low owned best walk stop mark
  let a := (s.put 4 (s.reg 5)).put 2 .nil
  have init := (setup.sound 0 (s:=s) (t:=a) rfl).1
  have ptr : s.reg 5=.ptr (loc b) := by rw [arg.base,low];rfl
  have at_ : Glide.State a loc b y (some b) := ⟨arg.zero,arg.cur,ptr,ptr⟩
  obtain ⟨u,first,eq,fr,here⟩ := path.runs (s:=a) st heap site.visible at_ rfl
  let v := u.put 2 .nil
  have enter := ((assign (.clear 2) : Small).sound 0 (s:=u) (t:=v) rfl).1
  have z : Zig.Args v loc left (T++[x]) y :=
    ⟨here.zero,here.cur,here.cand,fr.base.trans arg.base⟩
  obtain ⟨t,go,wired,f,head_⟩ :=
    Trim.sweep_runs (s:=v) walk st (eq.trans heap) blank z rfl stop m
  let c := t.put 2 (t.reg 1)
  have done_ := ((assign (.copy 1 2) : Small).sound 0 (s:=t) (t:=c) rfl).1
  have run := Routine.seq_runs 0 init (Routine.seq_runs 0 first
    (Routine.seq_runs 0 enter (Routine.seq_runs 0 go done_)))
  have la : a.size=s.size := rfl
  have lv : v.size=s.size := congrArg (fun k => k.keys.card) eq
  have lt : t.size=s.size := congrArg Finset.card (wired.keys.trans (congrArg _ heap.symm))
  have lu : u.size=s.size := lv
  refine ⟨c,run.mono ?_ (by simp [la,lv,lt,lu]),wired,⟨f.nil_.trans fr.nil_,f.base.trans fr.base,
    f.far_.trans fr.far_⟩,head_,?_⟩
  · rw [show setup.cost=4 by decide,show (assign (.clear 2) : Small).cost=1 by decide,
      show (assign (.copy 1 2) : Small).cost=1 by decide]
    unfold Trim.work
    omega
  · change t.reg 1≠.nil
    rw [head_]
    cases arc <;> simp [Publish.encode]

end Zig.Rebound

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
