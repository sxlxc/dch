module

public import DCH.Merger.Machine.ScanPivotNativeForwardEdit
import Mathlib.Tactic

/-! Read the source slots of both public neighbours and dispatch to the forward or backward bridge search. -/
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

namespace Zig.Forward
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def lowTest (d : Bool) : Small := .seq (assign (.clear 2)) (.seq (load 0 1 3)
  (.branch (.equal 2 3) .skip (load 3 (SharedHandle.side (!d)) 3)))

def highTest (d : Bool) : Small := .seq (load 0 6 4)
  (.branch (.equal 2 4) .skip (load 4 (SharedHandle.side d) 3))

def inspect (d : Bool) : Small :=
  .seq (lowTest d) (.branch (.equal 2 3) .skip (highTest d))

theorem low_exec (d : Bool) (st : Staged w I dir l r A B loc seen) (heap : s.heap=w.heap)
    (arg : s.reg 0=.ptr (loc p)) (cut : I.visible=left++p::right)
    (read : FingerTree.Code.read s.heap (loc p) 1=some (Publish.encode loc left.getLast?)) :
    ∃t,(lowTest d).exec s=some t ∧ t.heap=s.heap ∧ t.reg 0=s.reg 0 ∧
      t.reg 1=s.reg 1 ∧ t.reg 9=s.reg 9 ∧ t.reg 2=.nil ∧
      (t.reg 3≠.nil ↔ ∃b∈left.getLast?,b∈I.side (!d)) := by
  let m := s.put 2 .nil
  let u := m.put 3 (Publish.encode loc left.getLast?)
  have ev : (assign (.clear 2) : Small).exec s=some m := rfl
  have ld : (load 0 1 3).exec m=some u := load_exec arg read
  cases last : left.getLast? with
  | none =>
    have test : (Comparison.equal 2 3).target u=some true :=
      by simp [Comparison.target,u,m,Store.put,last,Publish.encode]
    exact ⟨u,by simp [lowTest,Script.exec,ev,ld,test],rfl,rfl,rfl,rfl,rfl,
      by simp [u,Store.put,last,Publish.encode]⟩
  | some b =>
    have vis : b∈I.visible := cut ▸ List.mem_append_left _ (List.mem_of_getLast? last)
    obtain ⟨val,field,owner⟩ := Mark.members st b vis (!d)
    have test : (Comparison.equal 2 3).target u=some false :=
      by simp [Comparison.target,u,m,Store.put,last,Publish.encode]
    have link : u.reg 3=.ptr (loc b) := by simp [u,Store.put,last,Publish.encode]
    have own : (load 3 (SharedHandle.side (!d)) 3).exec u=some (u.put 3 val) :=
      load_exec link (by change FingerTree.Code.read s.heap _ _=_;rw [heap];exact field)
    exact ⟨u.put 3 val,by simp [lowTest,Script.exec,ev,ld,test,own],rfl,rfl,rfl,rfl,rfl,
      by simpa [Store.put] using owner⟩

theorem high_exec (d : Bool) (st : Staged w I dir l r A B loc seen) (heap : s.heap=w.heap)
    (arg : s.reg 0=.ptr (loc p)) (cut : I.visible=left++p::right)
    (read : FingerTree.Code.read s.heap (loc p) 6=some (Publish.encode loc right.head?))
    (zero : s.reg 2=.nil) (high : s.reg 3≠.nil) :
    ∃t,(highTest d).exec s=some t ∧ t.heap=s.heap ∧ t.reg 0=s.reg 0 ∧
      t.reg 1=s.reg 1 ∧ t.reg 9=s.reg 9 ∧ t.reg 2=.nil ∧
      (t.reg 3≠.nil ↔ ∀y∈right.head?,y∈I.side d) := by
  let u := s.put 4 (Publish.encode loc right.head?)
  have ld : (load 0 6 4).exec s=some u := load_exec arg read
  cases edge_ : right.head? with
  | none =>
    have test : (Comparison.equal 2 4).target u=some true :=
      by simp [Comparison.target,u,zero,Store.put,edge_,Publish.encode]
    exact ⟨u,by simp [highTest,Script.exec,ld,test],rfl,rfl,rfl,rfl,zero,
      by simp [u,Store.put,high]⟩
  | some y =>
    obtain ⟨val,field,owner⟩ := Mark.members st y (Glide.advance_guard cut edge_).1 d
    have test : (Comparison.equal 2 4).target u=some false :=
      by simp [Comparison.target,u,zero,Store.put,edge_,Publish.encode]
    have link : u.reg 4=.ptr (loc y) := by simp [u,Store.put,edge_,Publish.encode]
    have own : (load 4 (SharedHandle.side d) 3).exec u=some (u.put 3 val) :=
      load_exec link (by change FingerTree.Code.read s.heap _ _=_;rw [heap];exact field)
    exact ⟨u.put 3 val,by simp [highTest,Script.exec,ld,test,own],rfl,rfl,rfl,rfl,zero,
      by simpa [Store.put] using owner⟩

theorem inspect_exec (d : Bool) (initial : Stored D dir l r A B I loc s.heap)
    (arg : s.reg 0=.ptr (loc p)) (cut : I.visible=left++p::right) :
    ∃t,(inspect d).exec s=some t ∧ t.heap=s.heap ∧ t.reg 0=s.reg 0 ∧
      t.reg 1=s.reg 1 ∧ t.reg 9=s.reg 9 ∧
      (Comparison.equal 2 3).target t=some (decide (¬Gate I d left right)) := by
  obtain ⟨reg,v⟩ := initial.1.index
  have st : Staged ⟨reg,s.heap⟩ I dir l r A B loc I.visible :=
    ⟨v.legal,v.roots,v.directory,v.left,v.right,v.unique,v.reserved,v.uniqueHandle,v.separate,
      v.privateHeaders,v.refs,fun _ _ => id⟩
  have links := initial.1.neighbors
  rw [cut,List.map_append,List.map_cons] at links
  obtain ⟨u,go,heap,keep,pkt,dir_,zero,ok⟩ := low_exec d st (s:=s) rfl arg cut
    (by simpa [name,Publish.encode,Option.map_map,Function.comp_def] using links.guards.1)
  by_cases high : u.reg 3=.nil
  · have test : (Comparison.equal 2 3).target u=some true := by simp [Comparison.target,zero,high]
    have no : ¬Gate I d left right := fun h => ok.mpr h.1 high
    exact ⟨u,by simp [inspect,Script.exec,go,test],heap,keep,pkt,dir_,by simpa [no] using test⟩
  · have test : (Comparison.equal 2 3).target u=some false :=
      by simp [Comparison.target,zero,Ne.symm high]
    obtain ⟨t,run,same,cur,a,b,n,h⟩ := high_exec d st heap (keep.trans arg) cut
      (by rw [heap];simpa [name,Publish.encode,Option.map_map,Function.comp_def] using links.guards.2)
      zero high
    refine ⟨t,by simp [inspect,Script.exec,go,test,run],same.trans heap,cur.trans keep,
      a.trans pkt,b.trans dir_,?_⟩
    have eq : Gate I d left right ↔ t.reg 3≠.nil := (and_iff_right (ok.mp high)).trans h.symm
    simp [Comparison.target,n,eq,eq_comm]

end Zig.Forward

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
