module

public import DCH.Merger.Machine.ScanPivotNativeReboundActual
import Mathlib.Tactic

/-! Reuse the retained two-bank prepasses, both upward and downward, on the revised scan. -/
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
def stride (d : Bool) : Routine 14 9 :=
  .seq 0 (Stride.cycle d) ((algorithm d).bank 4)

theorem stride_with (initial : Stored D dir l r A B I start s.heap)
    (valid : Relay.Valid I wallet) (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (path : Stride.Receipt I d p L f wallet F new_ j skipped) :
    ∃t es loc,(stride d).Runs (Relay.enter s start wallet) (Relay.enter t loc new_) (4425+537*L.length+551*(fresh_).length+150*j+500*charge (Special I d p L) skipped)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Relay.Valid target_ new_ ∧ Law target_ F ∧ Table t.heap target_ loc F := by
  obtain ⟨reg,es,ready,agree⟩ := initial.1.expose
  obtain ⟨left,right,M,j₁,j₂,cut,move,saved,plan,rfl⟩ := path
  have old := was_exclusive away dis
  obtain ⟨b,go,refs⟩ := Stride.cycle_runs initial valid law tab arg root old legal.present cut move saved
  have mid := (move.active (valid.law law) valid ready.legal legal.present old cut).1
  have writes := refs.frame
  have house := writes.stored initial
  obtain ⟨g,es',other,align_⟩ := house.1.expose
  obtain ⟨t,es'',loc,run,⟨h',src⟩,res,out,next_,fields⟩ := runs_with house mid refs.table
    (refs.pivot_.trans arg) (refs.root.trans root) (by rw [refs.packet];exact writes.packet packet)
    legal away dis private_ plan
  have result := Init.Result_transport src other rfl (s':=b) rfl res
  have output := Init.Owned_transport src other rfl (s':=b) rfl out
  have size : b.size=s.size := congrArg Finset.card writes.size
  rw [size] at run
  have transfer {i : ℕ} (ne : i∉owned dir l r A B es) :=
    private_rows ready agree other align_ ne
  obtain ⟨at_,after_⟩ := saved.survives valid mid old legal cut
  have act := Routine.seq_runs 0 go (Routine.bank_runs _ (book start new_) run)
  have eq : t.extend (book start new_) = Relay.enter t loc new_ := by
    unfold Relay.enter
    rw [Relay.agree at_ result.stable]
  rw [eq] at act
  refine ⟨t,es,loc,act.mono (by omega) (by omega),
    ⟨reg,ready⟩,⟨size ▸ result.size,result.stable,result.valid,result.output,?_,?_⟩,?_,after_,next_,fields⟩
  · obtain ⟨C,E,after,pkt,change⟩ := result.resident
    refine ⟨C,E,after,pkt,?_⟩
    unfold PrivateChange at change ⊢
    rw [writes.size] at change
    exact change
  · intro i hi ne
    exact (result.frame _ (writes.size ▸ hi) (transfer ne)).trans (writes.before ready agree ne)
  · intro cells hd ch i hi
    simpa [writes.size] using (output cells hd ch i hi).imp_right (not_imp_not.mp transfer)

theorem stride_runs (initial : Stored D dir l r A B I start s.heap)
    (valid : Relay.Valid I wallet) (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃F new_ j skipped t es loc,Stride.Receipt I d p L f wallet F new_ j skipped ∧
      (stride d).Runs (Relay.enter s start wallet) (Relay.enter t loc new_) (4425+537*L.length+551*(fresh_).length+150*j+500*charge (Special I d p L) skipped)
        (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Relay.Valid target_ new_ ∧ Law target_ F ∧ Table t.heap target_ loc F := by
  obtain ⟨_,_,old,_⟩ := initial.1.expose
  obtain ⟨_,_,_,_,path⟩ := Stride.receipt old law valid legal away dis
  obtain ⟨_,_,_,go⟩ := stride_with initial valid law tab arg root packet legal away dis private_ path
  exact ⟨_,_,_,_,_,_,_,path,go⟩



def retreat (d : Bool) : Routine 14 9 := .seq 0 (Back.prepass d) (stride d)

theorem retreat_runs (initial : Stored D dir l r A B I start s.heap)
    (valid : Relay.Valid I wallet) (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃F new_ k j skipped t es loc,Back.Receipt I d p L f wallet F new_ k j skipped ∧
      (retreat d).Runs (Relay.enter s start wallet) (Relay.enter t loc new_)
        (4702+537*L.length+551*(fresh_).length+180*k+150*j+500*charge (Special I d p L) skipped)
        (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Relay.Valid target_ new_ ∧ Law target_ F ∧ Table t.heap target_ loc F := by
  obtain ⟨_,_,ready,_⟩ := initial.1.expose
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  obtain ⟨M,k,step⟩ := Back.choose (d:=d) valid ready.legal (was_exclusive away dis) cut
  have mid := step.valid valid ready.legal cut
  obtain ⟨b,first,heap,h,pkt,dir_⟩ := step.runs initial valid tab arg cut
  obtain ⟨F,w,j,skip,t,es,loc,path,body,at_,out,frame,done_⟩ := stride_runs
    (s:=b) (heap ▸ initial) mid law (heap ▸ tab) (h.trans arg) (dir_.trans root)
    (by rw [pkt,heap];exact packet) legal away dis private_
  have size : b.size=s.size := by simp [Store.size,heap]
  rw [size] at body
  refine ⟨F,w,k,j,skip,t,es,loc,⟨_,_,_,cut,step,path⟩,
    (Routine.seq_runs 0 first body).mono (by omega) (by omega),heap ▸ at_,
    ⟨size ▸ out.size,out.stable,out.valid,out.output,?_,?_⟩,?_,done_⟩
  · rw [←heap];exact out.resident
  · rw [←heap];exact out.frame
  · simpa [OutputOwned,heap] using frame

end Zig.Rebound

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
