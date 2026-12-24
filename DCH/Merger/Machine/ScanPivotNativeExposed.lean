module

public import DCH.Merger.Machine.ScanPivotNativeConnect
import Mathlib.Tactic

/-! When the report is exactly the child packet, including deletion to an empty packet, the machine detects emptiness itself and refreshes either mixed boundary. It allocates only the new records and transfer rows. -/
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

namespace Mark

def exposed (d : Bool) : Routine 10 9 :=
  .seq 0 ((assign (.clear 3)).code 0)
    (.branch (.equal 3 1) (replace guardPair d) (replace (bond d) d))

theorem exposed_runs (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (gone : p∉L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (all_ : fresh_=L) :
    ∃t es loc,(exposed d).Runs s t (186+37*L.length+51*(fresh_).length)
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
    obtain ⟨t,es,loc,run,at_,result⟩ := silent (s:=b) initial arg root packet legal gone away
      dis private_ (all_.trans nil_)
    have choose := Routine.branch_runs (P:=replace guardPair d) (Q:=replace (bond d) d) check run
    rw [show guardCost=15 by decide,bound] at choose
    exact ⟨t,es,loc,(Routine.seq_runs 0 step choose).mono (by omega) (by omega),at_,pass result⟩
  · have check : (Comparison.equal 3 1).target b=some false := by
      simp [b,Store.put,Comparison.target,Function.update,Ne.symm (mt test.mp nil_)]
    obtain ⟨reg,es,ready,align_⟩ := initial.1.expose
    obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
    obtain ⟨t,loc,run,result⟩ := end_to_end (s:=b) initial ready rfl align_ arg root packet legal gone away
      dis private_ cut (bond d) (bondCost d) (fun _ _ _ _ _ _ updated snap => by
        obtain ⟨z,fix_,linked⟩ := bond_runs updated snap nil_ all_
        exact ⟨z,fix_,completed snap legal (absent ready legal gone away) dis d
          (fun _ h => Tie.inserted ready.legal legal gone (all_ ▸ h)) linked⟩)
    have choose := Routine.branch_runs (P:=replace guardPair d) (Q:=replace (bond d) d) check run
    rw [clock_closed,show bondCost d=43 by cases d <;> decide,bound] at choose
    exact ⟨t,es,loc,(Routine.seq_runs 0 step choose).mono (by omega) (by omega),⟨reg,ready⟩,pass result⟩

end Mark

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
