module

public import DCH.Merger.Machine.ScanPivotNativePeelPrepare
import Mathlib.Tactic

/-! Dispatch on equality with the retained upper endpoint. Each deleted endpoint moves the bank backwards once. -/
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

namespace Zig.Peel
open March Memo Trim Glide Region Anchor Relay
open Shield (Shelter Test)
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

def stock (I : Inputs) (d : Bool) (u : Point) (wallet : Wallet) :=
  180*Back.pos wallet I d u

def terminal (d : Bool) : Routine 14 9 :=
  .seq 0 (prepare d) ((Rebound.algorithm d).bank 4)

def merger (d : Bool) : Routine 14 9 :=
  .branch (.equal 0 (Relay.key d)) (terminal d) ((Shield.algorithm d).bank 4)

theorem runs (initial : Stored D dir l r A B I start s.heap)
    (tracked : Tracked I d b u wallet) (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (perm : Allowed I d b p L) :
    ∃F new_ v k t es loc,
      (merger d).Runs (Relay.enter s start wallet) (Relay.enter t loc new_)
        (4201+537*L.length+551*(fresh_).length+180*k)
        (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Law target_ F ∧ Table t.heap target_ loc F ∧ Tracked target_ d b v new_ ∧
      180*k+stock target_ d v new_≤stock I d u wallet+180 := by
  obtain ⟨_,_,ready,_⟩ := initial.1.expose
  have ok := ready.legal
  have off := was_exclusive away dis
  obtain ⟨x,hit⟩ := tracked.hit
  have flag : (Comparison.equal 0 (Relay.key d)).target (Relay.enter s start wallet)=
      some (decide (p=u)) := by
    rw [Comparison.target,by_key,show (Relay.enter s start wallet).reg 0=s.reg 0 from rfl,arg]
    have hp := upperVertices_subset _ (mem_upperChain.mp legal.exposed)
    have hu := upperVertices_subset _ (mem_upperChain.mp tracked.high.2)
    have eq : start p=start u ↔ p=u := ⟨fun e => tab.keys hp hu e,fun e => e ▸ rfl⟩
    simp [hit,Publish.encode,eq]
  have sz : (Relay.enter s start wallet).size=s.size := rfl
  by_cases end_ : p=u
  · rw [decide_eq_true end_] at flag
    subst u
    obtain ⟨v,left,right,cut,last,hv,lt,span,edge_⟩ := tracked.shrink ok off legal perm
    obtain ⟨c,new_,k,first,heap,cur,pkt,dir_,known,next,hit',fee⟩ :=
      prepare_runs initial tab arg tracked off legal cut last hv lt
    obtain ⟨F,t,es,loc,run,at_,out,frame,law_,tab_⟩ := raw (s:=c) (heap ▸ initial) law
      (heap ▸ tab) (cur.trans arg) (dir_.trans root) (by rw [pkt,heap];exact packet)
      legal away dis private_ edge_
    have size : c.size=s.size := by simp [Store.size,heap]
    have second : ((Rebound.algorithm d).bank 4).Runs (Relay.enter c start new_)
        (Relay.enter t loc new_) (3897+537*L.length+551*(fresh_).length)
        (c.size+2*L.length+(fresh_).length) := by
      unfold Relay.enter
      rw [agree known out.stable]
      exact Routine.bank_runs _ (book start new_) run
    have go := Routine.branch_runs (Q:=(Shield.algorithm d).bank 4) flag
      (Routine.seq_runs 0 first second)
    refine ⟨F,new_,v,k,t,es,loc,go.mono (by omega) (by omega),heap ▸ at_,
      Handoff.result_change out heap rfl rfl,?_,law_,tab_,⟨span,next,hit'⟩,?_⟩
    · simpa [OutputOwned,heap] using frame
    · unfold stock;omega
  · rw [decide_eq_false end_] at flag
    have lt : p.1<u.1 := (tracked.toSpan.maximal ok legal.present).lt_of_ne (fun eq =>
      end_ (upperVertex_x_injective (mem_upperChain.mp legal.exposed) (mem_upperChain.mp tracked.high.2) eq))
    obtain ⟨_,shelter⟩ := tracked.shelter off (perm.1.trans lt)
    have mode : Test I d p f wallet := shelter.neighbors tracked.valid off legal.exposed perm.1 lt
    obtain ⟨y,next⟩ := mode.next
    obtain ⟨t,es,loc,run,at_,out,frame,law_,tab_⟩ :=
      Shield.local_call initial law tab arg root packet legal away dis private_ mode tracked.valid
    have eq := agree tracked.valid out.stable
    have fixed : Shield.trim wallet d p=wallet := by funext g;simp [Shield.trim,hit,Ne.symm end_]
    have valid := Shield.prune_valid tracked.valid off legal next
    rw [fixed] at valid
    have small := Routine.bank_runs _ (book start wallet) run
    have go := Routine.branch_runs (P:=terminal d) flag small
    refine ⟨_,wallet,u,0,t,es,loc,?_,at_,out,frame,law_,tab_,
      ⟨tracked.toSpan.inner ok legal perm end_,valid,tracked.hit⟩,?_⟩
    · unfold Relay.enter
      rw [eq]
      exact go.mono (by omega) (by omega)
    · simp [stock,Back.pos,Solo.other_after]

end Zig.Peel

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
