module

public import DCH.Merger.Machine.ScanPivotNativeMixed
import Mathlib.Tactic

/-! Choose the empty or nonempty packet path by inspecting the borrowed packet itself. The algorithm does not receive an initial side for the suffix, its vertices, its endpoint or even its length. -/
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

namespace Crossing

def Span (I J : Inputs) (p : Point) (L : List Point) : Prop :=
  ∃arc,I.report J=L++arc ∧
    ∀left right,I.visible=left++p::right → ∃g,∀q∈arc++right.head?.toList,q∈J.side g

theorem span_nil : Span I J p [] ↔ Tangent.Run I J p := by simp [Span,Tangent.Run]

theorem span_exact (legal : LegalReplace I d p L) (eq : fresh_=L) : Span I target_ p L := by
  refine ⟨[],by simpa using eq,?_⟩
  intro left right cut
  cases right with
  | nil => exact ⟨false,by simp⟩
  | cons q qs =>
    have mem : q∈I.visible := cut ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have inc := upperChain_increasing I.points
    change List.Pairwise _ I.visible at inc
    rw [cut] at inc
    have lt : p.1<q.1 := (List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).1 q List.mem_cons_self
    obtain ⟨g,hq⟩ := Retained.visible_owned _ (legal.survivors mem (fun eq => lt.ne' (congrArg Prod.fst eq)))
    exact ⟨g,by simpa using hq⟩

def proper (d : Bool) : Routine 10 9 :=
  .seq 0 ((assign (.clear 3)).code 0) (.branch (.equal 3 1) (Tangent.update d) (nonempty d))

theorem proper_runs (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (gone : p∉L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (span : Span I target_ p L) :
    ∃t es loc,(proper d).Runs s t (313+37*L.length+127*(fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Result D s t dir l r A B es I d p L start loc := by
  let b := s.put 3 .nil
  have step : ((assign (.clear 3)).code 0).Runs s b 1 s.size :=
    ((assign (.clear 3)).sound 0 (s:=s) (t:=b) rfl).1
  have bound : b.size=s.size := rfl
  have test : s.reg 1=.nil ↔ L=[] := by
    obtain ⟨ys,hi,_,pt,_⟩ := packet.contents
    cases ys <;> simp [hi,←pt,head]
  have pass {t es loc} (out : Result D b t dir l r A B es I d p L start loc) :
      Result D s t dir l r A B es I d p L start loc :=
    ⟨out.size,out.stable,out.valid,out.output,out.resident,out.frame⟩
  by_cases nil_ : L=[]
  · have check : (Comparison.equal 3 1).target b=some true := by
      simp [b,Store.put,Comparison.target,Function.update,test.mpr nil_]
    have one : Tangent.Run I target_ p := span_nil.mp (by simpa only [nil_] using span)
    obtain ⟨t,es,loc,run,at_,result⟩ := Tangent.update_runs (s:=b) initial arg root packet legal gone away
      dis private_ one
    have pick := Routine.branch_runs (P:=Tangent.update d) (Q:=nonempty d) check run
    exact ⟨t,es,loc,(Routine.seq_runs 0 step pick).mono (by omega) (by omega),at_,pass result⟩
  · have check : (Comparison.equal 3 1).target b=some false := by
      simp [b,Store.put,Comparison.target,Function.update,Ne.symm (mt test.mp nil_)]
    obtain ⟨arc,eq,one⟩ := span
    obtain ⟨t,es,loc,run,at_,result⟩ := nonempty_runs (s:=b) initial arg root packet legal gone away
      dis private_ nil_ eq one
    have pick := Routine.branch_runs (P:=Tangent.update d) (Q:=nonempty d) check run
    have count := congrArg List.length eq
    rw [List.length_append] at count
    exact ⟨t,es,loc,(Routine.seq_runs 0 step pick).mono (by omega) (by omega),at_,pass result⟩

def algorithm (d : Bool) : Routine 10 9 :=
  .seq 0 (Init.compareHead.code 0) (.branch (.equal 6 7) ((assign (.clear 0)).code 0) (proper d))

theorem runs (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (span : p∉L → Span I target_ p L) :
    ∃t es loc,(algorithm d).Runs s t (327+37*L.length+127*(fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Result D s t dir l r A B es I d p L start loc := by
  obtain ⟨u,exec,heap,entry,pkt,dir_,test⟩ := Init.compareHead_exec initial arg packet legal
  have sz : u.size=s.size := by simp [Store.size,heap]
  have check := (Init.compareHead.sound 0 exec).1
  have paid : Init.compareHead.cost≤12 := by decide
  have pass {es t loc} (out : Result D u t dir l r A B es I d p L start loc) :
      Result D s t dir l r A B es I d p L start loc :=
    ⟨sz ▸ out.size,out.stable,out.valid,out.output,by rw [←heap];exact out.resident,by rw [←heap];exact out.frame⟩
  by_cases keep : p∈L
  · rw [decide_eq_true keep] at test
    obtain ⟨reg,es,ready,_⟩ := initial.1.expose
    have tiny : ((assign (.clear 0)).code 0).Runs u (u.put 0 .nil) 1 u.size :=
      ((assign (.clear 0)).sound 0 (s:=u) (t:=u.put 0 .nil) rfl).1
    have branch := Routine.branch_runs (P:=(assign (.clear 0)).code 0) (Q:=proper d) test tiny
    exact ⟨_,es,start,(Routine.seq_runs 0 check branch).mono (by omega) (by omega),
      ⟨reg,ready⟩,pass (Init.unchanged (heap ▸ initial) legal keep)⟩
  · rw [decide_eq_false keep] at test
    obtain ⟨t,es,loc,run,at_,out⟩ :=
      proper_runs (s:=u) (heap ▸ initial) (entry.trans arg) (dir_.trans root)
        (by rw [pkt,heap];exact packet) legal keep away dis private_ (span keep)
    have branch := Routine.branch_runs (P:=(assign (.clear 0)).code 0) (Q:=proper d) test run
    exact ⟨_,es,loc,(Routine.seq_runs 0 check branch).mono (by omega) (by omega),
      heap ▸ at_,pass out⟩

end Crossing

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
