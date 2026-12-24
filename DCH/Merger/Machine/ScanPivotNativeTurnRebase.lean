module

public import DCH.Merger.Machine.ScanPivotNativeTurnNarrow
import Mathlib.Tactic

/-! A native finger reset follows the old left bridge and then traverses only successor links. -/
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

namespace Zig.Turn
open March Memo Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point}

def rest (d : Bool) : Routine 10 9 := .seq 0 ((assign (.copy 5 4)).code 0)
  (.seq 0 (Glide.seekAhead (!d)) (.seq 0 (yes.code 0) (.seq 0 Trim.search (no.code 0))))

def branch (d : Bool) : Routine 10 9 := .seq 0 ((Swing.membership 1 d).code 0)
  (.branch (.equal 2 0) (rest d) (yes.code 0))

def body (d : Bool) : Routine 10 9 := .seq 0 Trim.inspect
  (.branch (.equal 2 0) (branch d) Tangent.halt)

def seek (d : Bool) : Routine 10 9 := .repeatWhile (.equal 2 0) 0 (body d)

def fee (arc skipped : List Point) (j : ℕ) :=
  640+350*(arc.length+skipped.length)+150*j

def Answer (s : Local) (h : Storage) (loc : Point → ℕ) (J : Inputs) (d : Bool)
    (arc : List Point) (y : Point) (j : ℕ) (skipped : List Point) :=
  ∃t,(seek d).Runs s t (fee arc skipped j) s.size ∧ Wired h t.heap J loc (arc++[y]) ∧
    Stayed s t ∧ t.reg 1=Publish.encode loc (arc++[y]).head?

theorem rest_runs (site : Slice J left arc right (!d) Q P x)
    (path : Glide.Climb J (!d) x b R j)
    (walk : Trail J left arc right (!d) R P x skipped)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (blank : Blank w.heap loc arc) (arg : Zig.Args s loc left Q x) (start_ : s.reg 2=.nil)
    (guard_ : Stop J arc R P barrier) (m : Marker w.heap dir loc barrier)
    (low : left.getLast?=some b) :
    ∃t,(rest d).Runs s t (390+320*(arc.length+(clip barrier skipped).length)+150*j) s.size ∧
      Wired w.heap t.heap J loc (arc++[x]) ∧ Stayed s t ∧
      t.reg 1=Publish.encode loc (arc++[x]).head? ∧ t.reg 2≠.nil := by
  let c := s.put 4 (s.reg 5)
  have prep := ((assign (.copy 5 4)).sound 0 (s:=s) (t:=c) rfl).1
  have base : s.reg 5=.ptr (loc b) := by rw [arg.base,low];rfl
  have init : Glide.State c loc b x (some b) := ⟨arg.zero,arg.cur,base,base⟩
  obtain ⟨u,go,eq,stay,done_⟩ := path.runs (s:=c) st heap site.visible init start_
  let a := u.put 2 .nil
  have next_ := (yes.sound 0 (s:=u) (t:=a) rfl).1
  have args : Zig.Args a loc left R x := ⟨done_.zero,done_.cur,done_.cand,stay.base.trans arg.base⟩
  obtain ⟨v,run,wire,g,cur⟩ := Trim.sweep_runs (s:=a) walk st (eq.trans heap) blank args rfl guard_ m
  let t := v.put 2 (v.reg 1)
  have end_ := (no.sound 0 (s:=v) (t:=t) rfl).1
  have act := Routine.seq_runs 0 prep (Routine.seq_runs 0 go (Routine.seq_runs 0 next_
    (Routine.seq_runs 0 run end_)))
  have size : c.size=s.size := rfl
  have us : u.size=c.size := congrArg (fun k => k.keys.card) eq
  have as_ : a.size=u.size := rfl
  have vs : v.size=s.size := congrArg Finset.card (wire.keys.trans (congrArg _ heap.symm))
  have kept : Stayed s a := ⟨stay.nil_,stay.base,stay.far_⟩
  have final := kept.trans g
  refine ⟨t,act.mono ?_ (by simp [vs,as_,us,size]),wire,
    ⟨final.nil_,final.base,final.far_⟩,cur,?_⟩
  · rw [show (assign (.copy 5 4) : Small).cost=1 by decide,show yes.cost=1 by decide,
      show no.cost=1 by decide]
    unfold Trim.work
    omega
  · change v.reg 1≠.nil
    rw [cur]
    cases arc <;> simp [Publish.encode]

end Zig.Turn

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
