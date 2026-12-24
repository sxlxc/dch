module

public import DCH.Merger.Machine.ScanPivotNativeRenewControl
import Mathlib.Tactic

/-! The potential depends on the current heap and the two register pairs. No external phase marks need to be supplied. -/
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

open Rebound (charge Special)
open Boundary (Match Marks)
theorem Receipt.bound (rc : Receipt I d p L f wallet F new_ k j skipped)
    (ok : I.Legal) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_) :
    k≤(I.side (!d)).length ∧ j≤2*(I.side (!d)).length ∧ skipped.Nodup ∧
      skipped⊆I.side (!d) ∧ ∀z∈skipped,z∉fresh_ := by
  rcases rc with ⟨_,_,_,rfl,rfl,rfl⟩|⟨_,step⟩
  · simp
  · exact step.bound ok old valid legal away dis

def stock (I : Inputs) (f : Mate) (wallet : Wallet) := Rebound.potential I f wallet (marks wallet)

theorem cap : stock I f wallet≤2840*RimDelete.count I := Shield.reserve

def advance (wallet : Wallet) (d : Bool) (y : Point) : Marks :=
  fun g => if g=d then .regular (.vertex y) else marks wallet g

theorem result (held : Match new_ (advance wallet d y)) : advance wallet d y=marks new_ := by
  funext g
  have h := held g
  by_cases eq : g=d
  · subst g
    simp only [advance,↓reduceIte,Boundary.mark] at h ⊢
    obtain ⟨x,hit⟩ := h.held y rfl
    simp [Shield.marks,Shield.spot,hit]
  · simp only [advance,eq,↓reduceIte] at h ⊢
    cases e : wallet g with
    | none =>
      have miss : new_ g=none := by
        rw [Shield.marks,Shield.spot,e] at h
        exact h
      simp [Shield.marks,Shield.spot,miss,e]
    | some pair =>
      obtain ⟨u,x⟩ := pair
      rw [Shield.marks,Shield.spot,e] at h
      obtain ⟨q,hit⟩ := h.held u rfl
      simp [Shield.marks,Shield.spot,hit,e]

theorem combined (path : Receipt I d p L f wallet F new_ k j skipped)
    (ready : Ready a I dir l r A B es) (law : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (pass : Pass I d p L f wallet) :
    180*k+150*j+500*charge (Special I d p L) skipped+stock target_ F new_≤
      stock I f wallet+3520+2840*L.length := by
  rcases path with ⟨⟨test,ne⟩,rfl,rfl,rfl,rfl,rfl⟩|⟨no,rc⟩
  · have fee := (Shield.protected_cost (F:=Shield.bookAfter f p L) test ready.legal valid
      legal away dis (Shield.holds new_)).2
    rw [Shield.stationary (untouched ne),untouched ne] at fee
    simp [charge,stock]
    omega
  obtain ⟨left,y,right,cut,h,entry⟩ := pass.resolve_left no
  have go : RimDelete.Motion I d p L (marks wallet) (advance wallet d y) := by
    refine .inl ⟨?_,.inl ?_⟩
    · rintro ⟨_,_,top⟩
      cases (same_position cut top).2
    · simp only [Boundary.Motion,advance,↓reduceIte,Bool.not_eq_self]
      exact .edit cut h entry
  obtain ⟨live,fee⟩ := RimDelete.combined rc ready law valid legal away dis (Shield.holds _) go
  rw [result live] at fee
  exact fee

theorem billed (e : Handoff.Extra) (initial : Stored D dir l r A B I start s.heap)
    (valid : Relay.Valid I wallet) (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (pass : Pass I d p L f wallet) :
    ∃F new_ k j skipped t es loc e' time,Receipt I d p L f wallet F new_ k j skipped ∧
      (merger d).Runs (Handoff.wide s start wallet e) (Handoff.wide t loc new_ e') time
        (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Relay.Valid target_ new_ ∧ Law target_ F ∧ Table t.heap target_ loc F ∧
      time+stock target_ F new_≤stock I f wallet+9419*(1+L.length+(fresh_).length) := by
  obtain ⟨F,new_,k,j,skipped,t,es,loc,e',path,go,⟨reg,ready⟩,res,out,next_,law',fields⟩ :=
    runs e initial valid law tab arg root packet legal away dis private_
  have fee := combined path ready law valid legal away dis pass
  exact ⟨F,new_,k,j,skipped,t,es,loc,e',_,path,go,⟨reg,ready⟩,res,out,next_,law',fields,by omega⟩

end Zig.Renew

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
