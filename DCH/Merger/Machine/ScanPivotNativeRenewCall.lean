module

public import DCH.Merger.Machine.ScanPivotNativeShieldPrimed
import Mathlib.Tactic

/-! When a request deletes the tracked guard itself, renew that contact on the next public point. The test is one comparison of handle addresses. -/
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

namespace Zig.Renew
open March Memo Trim Glide Region Anchor Relay
open Shield (marks Test Trace)
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

open Handoff
open Rebound (charge Special)

def Pivot (wallet : Wallet) (d : Bool) (p : Point) :=
  (wallet d).map Prod.fst=some p

def Accept (I : Inputs) (d : Bool) (p : Point) (f : Mate) (wallet : Wallet) :=
  Test I d p f wallet ∧ ¬Pivot wallet d p

def Receipt (I : Inputs) (d : Bool) (p : Point) (L : List Point) (f : Mate) (wallet : Wallet)
    (F : Mate) (new_ : Wallet) (k j : ℕ) (skipped : List Point) :=
  (Accept I d p f wallet ∧ F=Shield.bookAfter f p L ∧ new_=wallet ∧ k=0 ∧ j=0 ∧ skipped=[]) ∨
    (¬Accept I d p f wallet ∧ RimDelete.Receipt I d p L f wallet F new_ k j skipped)

def merger (d : Bool) : Routine 16 9 :=
  .branch (.equal 0 (Fin.castAdd 2 (Relay.key d))) (RimDelete.merger d) (Shield.merger d)

theorem test (arg : s.reg 0=.ptr (loc p)) (tab : Table s.heap I loc f)
    (hp : p∈I.points) (valid : Relay.Valid I wallet) (d : Bool) (e : Extra) :
    (Comparison.equal 0 (Fin.castAdd 2 (Relay.key d))).target (wide s loc wallet e)=
      some (decide (Pivot wallet d p)) := by
  have key_ : (wide s loc wallet e).reg (Fin.castAdd 2 (Relay.key d))=
      Publish.encode loc ((wallet d).map Prod.fst) := by cases d <;> rfl
  rw [Comparison.target,key_,show (wide s loc wallet e).reg 0=s.reg 0 from rfl,arg]
  cases h : wallet d with
  | none => simp [Publish.encode,Pivot,h]
  | some pair =>
    obtain ⟨u,x⟩ := pair
    have hu := upperVertices_subset _ (mem_upperChain.mp (valid _ _ _ h).1.2)
    have eq : loc p=loc u ↔ u=p := ⟨fun e => tab.keys hu hp e.symm,fun e => e ▸ rfl⟩
    simp [Publish.encode,eq,Pivot,h]

theorem untouched (no : ¬Pivot wallet d p) : Shield.trim wallet d p=wallet := by
  funext g;unfold Pivot at no;simp [Shield.trim,no]

theorem runs (e : Extra) (initial : Stored D dir l r A B I start s.heap)
    (valid : Relay.Valid I wallet) (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃F new_ k j skipped t es loc e',Receipt I d p L f wallet F new_ k j skipped ∧
      (merger d).Runs (wide s start wallet e) (wide t loc new_ e')
        (5899+687*L.length+551*(fresh_).length+180*k+150*j+500*charge (Special I d p L) skipped)
        (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Relay.Valid target_ new_ ∧ Law target_ F ∧ Table t.heap target_ loc F := by


  have flag := test arg tab (upperVertices_subset _ (mem_upperChain.mp legal.exposed)) valid d e
  have age : (wide s start wallet e).size=s.size := rfl
  by_cases on : Pivot wallet d p
  · rw [decide_eq_true on] at flag
    obtain ⟨F,w,k,j,skip,t,es,loc,e',path,body,proof⟩ :=
      RimDelete.runs e initial valid law tab arg root packet legal away dis private_
    exact ⟨F,w,k,j,skip,t,es,loc,e',.inr ⟨fun h => h.2 on,path⟩,
      (Routine.branch_runs (Q:=Shield.merger d) flag body).mono (by omega) (by omega),proof⟩
  · rw [decide_eq_false on] at flag
    obtain ⟨F,w,k,j,skip,t,es,loc,e',path,body,proof⟩ :=
      Shield.runs e initial valid law tab arg root packet legal away dis private_
    refine ⟨F,w,k,j,skip,t,es,loc,e',?_,
      (Routine.branch_runs (P:=RimDelete.merger d) flag body).mono (by omega) (by omega),proof⟩
    rcases path with ⟨h,m,chosen,cost⟩|⟨miss,route⟩
    · exact .inl ⟨⟨h,on⟩,m,chosen.trans (untouched on),cost⟩
    · exact .inr ⟨fun h => miss h.1,route⟩

end Zig.Renew

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
