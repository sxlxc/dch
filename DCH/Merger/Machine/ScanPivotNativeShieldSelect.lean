module

public import DCH.Merger.Machine.ScanPivotNativeShieldContact
import Mathlib.Tactic

/-! Select and initialize one source bank. No contact is needed when that source has no public point, including on the empty merger. -/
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

def fromEnd : Small := .seq (assign (.clear 0)) (.seq openEnd (assign (.clear 4)))

theorem start_exec (initial : Stored D dir l r A B I loc s.heap) (root : s.reg 9=.ptr dir) :
    ∃t,fromEnd.exec s=some t ∧ t.heap=s.heap ∧ t.reg 9=.ptr dir ∧
      t.reg 0=.nil ∧ t.reg 4=.nil ∧ t.reg 1=Publish.encode loc I.visible.getLast? := by
  obtain ⟨reg,v⟩ := initial.1.index
  let w : Memory := ⟨reg,s.heap⟩
  have st : Staged w I dir l r A B loc I.visible :=
    ⟨v.legal,v.roots,v.directory,v.left,v.right,v.unique,v.reserved,v.uniqueHandle,v.separate,
      v.privateHeaders,v.refs,fun _ _ => id⟩
  let a := s.put 0 .nil
  have first : (assign (.clear 0) : Small).exec s=some a := rfl
  obtain ⟨b,ev,last,kept⟩ := open_exec (s:=a) st rfl root rfl
  obtain ⟨_,_,trace⟩ := (openEnd.sound 0 ev).1
  have stable : b.reg 9=a.reg 9 :=
    trace_reg (M:=(openEnd.code 0).machine) 9 trace (by decide +kernel)
  exact ⟨b.put 4 .nil,by simp only [fromEnd,Script.exec,first,Option.bind_some,ev];rfl,
    kept.heap,stable.trans root,kept.blank,rfl,last⟩

def select (d : Bool) : Routine 10 9 := .seq 0 (fromEnd.code 0) (.seq 0 (find d)
  (.branch (.equal 1 0) ((assign (.clear 4)).code 0) contact))

abbrev Entry := Option (Point × Point)
def Supplied (I : Inputs) (d : Bool) (entry : Entry) :=
  entry.map Prod.fst=Last I d ∧
  ∀u x,entry=some (u,x) → Public I d u ∧ Directed I x u ∧ x∈I.points

theorem select_runs (initial : Stored D dir l r A B I loc s.heap) (off : exclusive I)
    (root : s.reg 9=.ptr dir) (d : Bool) :
    ∃t e,(select d).Runs s t (320+12*I.visible.length+180*(I.side (!d)).length) s.size ∧
      t.heap=s.heap ∧ t.reg 9=.ptr dir ∧ Supplied I d e ∧
      t.reg 1=Publish.encode loc (e.map Prod.fst) ∧ t.reg 4=Publish.encode loc (e.map Prod.snd) := by
  obtain ⟨a,ev,heap,dir_,zero,empty_,cur⟩ := start_exec initial root
  obtain ⟨b,run,same,nil_,base,last⟩ :=
    find_runs (s:=a) (P:=I.visible) (Q:=[]) d (heap ▸ initial) (by simp) dir_ zero empty_ cur
  change b.reg 1=Publish.encode loc (Last I d) at last
  have first := (fromEnd.sound 0 ev).1
  have size : a.size=s.size := by simp [Store.size,heap]
  have eq : b.heap=s.heap := same.trans heap
  have size' : b.size=s.size := by simp [Store.size,eq]
  have cap : fromEnd.cost≤70 := by decide +kernel
  cases h : Last I d with
  | none =>
    have check : (Comparison.equal 1 0).target b=some true := by
      simp [Comparison.target,last,h,nil_,Publish.encode]
    let t := b.put 4 .nil
    have end_ : (assign (.clear 4) : Small).exec b=some t := rfl
    have act := Routine.seq_runs 0 first (Routine.seq_runs 0 run
      (Routine.branch_runs (Q:=contact) check ((assign (.clear 4)).sound 0 end_).1))
    refine ⟨t,none,act.mono ?_ (by omega),eq,base,⟨h.symm,by simp⟩,?_,rfl⟩
    · rw [show (assign (.clear 4) : Small).cost=1 by decide];omega
    · rw [h] at last;exact last
  | some u =>
    have pos : b.reg 1=.ptr (loc u) := by rw [last,h];rfl
    have check : (Comparison.equal 1 0).target b=some false := by simp [Comparison.target,pos,nil_]
    have hit := List.mem_filter.mp (List.mem_of_getLast? h)
    have pub : Public I d u := ⟨of_decide_eq_true hit.2,hit.1⟩
    obtain ⟨t,x,body,heap',dir',cur_,cand,ray,live⟩ :=
      contact_runs (s:=b) (eq ▸ initial) off pub base nil_ pos
    have act := Routine.seq_runs 0 first (Routine.seq_runs 0 run
      (Routine.branch_runs (P:=(assign (.clear 4)).code 0) check body))
    refine ⟨t,some (u,x),act.mono (by omega) (by omega),heap'.trans eq,dir',⟨h.symm,?_⟩,cur_,cand⟩
    intro q z hz
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hz)
    exact ⟨pub,ray,live⟩

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
