module

public import DCH.Merger.Machine.ScanPivotNativeTrimEditOwned
import Mathlib.Tactic

/-! The empty-packet and retained-coordinate branches also return shells disjoint from all client rows. -/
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

namespace Clip

theorem select_owned {budget : ℕ} {idle repair : Routine 10 9} (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (paid_ : 1≤budget)
    (silent : ∀{u : Local},Stored D dir l r A B I start u.heap →
      u.reg 0=.ptr (start p) → u.reg 9=.ptr dir → Packet D u.heap L (u.reg 1) → L=[] →
      ∃t es loc,idle.Runs u t budget (u.size+2*L.length+(fresh_).length) ∧
        (∃reg,Ready ⟨reg,u.heap⟩ I dir l r A B es) ∧ Result D u t dir l r A B es I d p L start loc ∧ OutputOwned u t dir l r A B es)
    (active : ∀{u : Local},Stored D dir l r A B I start u.heap →
      u.reg 0=.ptr (start p) → u.reg 9=.ptr dir → Packet D u.heap L (u.reg 1) → p∉L → L≠[] →
      ∃t es loc,(replace repair d).Runs u t budget (u.size+2*L.length+(fresh_).length) ∧
        (∃reg,Ready ⟨reg,u.heap⟩ I dir l r A B es) ∧ Result D u t dir l r A B es I d p L start loc ∧ OutputOwned u t dir l r A B es) :
    ∃t es loc,(selectCall idle repair d).Runs s t (budget+17)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es := by
  let b := s.put 3 .nil
  have first : ((assign (.clear 3)).code 0).Runs s b 1 s.size :=
    ((assign (.clear 3)).sound 0 (s:=s) (t:=b) rfl).1
  have size : b.size=s.size := rfl
  have empty : s.reg 1=.nil ↔ L=[] := by
    obtain ⟨ys,hi,_,pt,_⟩ := packet.contents
    cases ys <;> simp [hi,←pt,head]
  have pass {u t : Local} {es loc} (heap : u.heap=s.heap) (out : Result D u t dir l r A B es I d p L start loc ∧ OutputOwned u t dir l r A B es) :
      Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es := by
    obtain ⟨out,frame⟩ := out
    refine ⟨?_,?_⟩
    · have sz : u.size=s.size := by simp [Store.size,heap]
      exact ⟨sz ▸ out.size,out.stable,out.valid,out.output,by rw [←heap];exact out.resident,by rw [←heap];exact out.frame⟩
    · simpa [OutputOwned,heap] using frame
  by_cases ne : L=[]
  · have test : (Comparison.equal 3 1).target b=some true := by
      simp [b,Store.put,Comparison.target,Function.update,empty.mpr ne]
    obtain ⟨t,es,loc,run,at_,result⟩ := silent (u:=b) initial arg root packet ne
    have pick := Routine.branch_runs (P:=idle) (Q:=dispatch repair d) test run
    exact ⟨t,es,loc,(Routine.seq_runs 0 first pick).mono (by omega) (by omega),at_,pass (u:=b) rfl result⟩
  have test : (Comparison.equal 3 1).target b=some false := by
    simp [b,Store.put,Comparison.target,Function.update,Ne.symm (mt empty.mp ne)]
  obtain ⟨u,exec,eq,entry,pkt,dir_,check⟩ := Init.compareHead_exec (s:=b) initial arg packet legal
  have heap : u.heap=s.heap := eq
  have sz : u.size=s.size := by simp [Store.size,heap]
  have go := (Init.compareHead.sound 0 exec).1
  have paid : Init.compareHead.cost≤12 := by decide
  have done_ {t : Local} {k} (run : (dispatch repair d).Runs b t k (s.size+2*L.length+(fresh_).length))
      (cost : k≤budget+14) :
      (selectCall idle repair d).Runs s t (budget+17)
        (s.size+2*L.length+(fresh_).length) := by
    have act := Routine.branch_runs (P:=idle) (Q:=dispatch repair d) test run
    exact (Routine.seq_runs 0 first act).mono (by omega) (by omega)
  by_cases keep : p∈L
  · rw [decide_eq_true keep] at check
    obtain ⟨reg,es,ready,_⟩ := initial.1.expose
    have tiny : ((assign (.clear 0)).code 0).Runs u (u.put 0 .nil) 1 u.size :=
      ((assign (.clear 0)).sound 0 (s:=u) (t:=u.put 0 .nil) rfl).1
    have branch_ := Routine.branch_runs (P:=(assign (.clear 0)).code 0) (Q:=replace repair d) check tiny
    refine ⟨_,es,start,done_ ((Routine.seq_runs 0 go branch_).mono le_rfl (by omega)) (by omega),
      ⟨reg,ready⟩,pass heap ⟨Init.unchanged (heap ▸ initial) legal keep,?_⟩⟩
    intro xs hd
    cases xs with
    | nil => simp
    | cons c cs => exact False.elim (Word.noConfusion (show Word.nil=.ptr c.addr from hd))
  · rw [decide_eq_false keep] at check
    have pkt' : u.reg 1=s.reg 1 := pkt
    obtain ⟨t,es,loc,run,at_,out⟩ :=
      active (u:=u) (heap ▸ initial) (entry.trans arg) (dir_.trans root)
        (by rw [pkt',heap];exact packet) keep ne
    have branch_ := Routine.branch_runs (P:=(assign (.clear 0)).code 0) (Q:=replace repair d) check run
    exact ⟨_,es,loc,done_ ((Routine.seq_runs 0 go branch_).mono le_rfl (by omega)) (by omega),
      heap ▸ at_,pass heap out⟩


end Clip

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
