module

public import DCH.Merger.Machine.ScanPivotNativeShieldCredit
import Mathlib.Tactic

/-! A potential inequality on the same 16-register execution. Protected steps require no monotone ordering or restriction on the incoming packet. -/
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

open Boundary
open Handoff (Matches)
open Rebound (potential charge Special)
variable {o c : Boundary.Position} {a₀ a₁ : Marks}

theorem Receipt.bound (rc : Receipt I d p L f wallet F new_ k j skipped)
    (ok : I.Legal) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_) :
    k≤(I.side (!d)).length ∧ j≤2*(I.side (!d)).length ∧ skipped.Nodup ∧
      skipped⊆I.side (!d) ∧ ∀z∈skipped,z∉fresh_ := by
  rcases rc with ⟨_,_,_,rfl,rfl,rfl⟩|⟨_,step⟩
  · simp
  · exact step.bound ok old valid legal away dis

def Motion (I : Inputs) (d : Bool) (p : Point) (L : List Point) (f : Mate) (wallet : Wallet) (a b : Marks) :=
  if Test I d p f wallet then b=move a d p else RimDelete.Motion I d p L a b

theorem protected_cost (test : Test I d p f wallet) (ok : I.Legal) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (live : Match wallet a₀) :
    Match (trim wallet d p) (move a₀ d p) ∧
      potential target_ F (trim wallet d p) (move a₀ d p)≤potential I f wallet a₀+900+2840*L.length := by
  obtain ⟨y,next⟩ := test.next
  obtain ⟨here,main⟩ := active (F:=F) (f:=f) ok (was_exclusive away dis) valid (live d) legal away
  obtain ⟨there,alt⟩ := idle (F:=F) (f:=f) ok valid (live (!d)) legal away dis next
  have at_ : move a₀ d p d=retire (a₀ d) p := by simp [move]
  have off : move a₀ d p (!d)=a₀ (!d) := by cases d <;> simp [move]
  constructor
  · intro g
    by_cases eq : g=d
    · rw [eq,at_];exact here
    have id : g=(!d) := by cases g <;> cases d <;> first |rfl|contradiction
    rw [id,off];exact there
  · unfold Rebound.potential
    rw [Boundary.split d,Boundary.split (I:=I) d,at_,off]
    omega

theorem combined (path : Receipt I d p L f wallet F new_ k j skipped)
    (ready : Ready a I dir l r A B es) (law : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (live : Match wallet a₀) (pass : Motion I d p L f wallet a₀ a₁) :
    Match new_ a₁ ∧
    180*k+150*j+500*charge (Special I d p L) skipped+potential target_ F new_ a₁≤
      potential I f wallet a₀+3520+2840*L.length := by
  rcases path with ⟨test,rfl,rfl,rfl,rfl,rfl⟩|⟨no,rc⟩
  · rw [Motion,ite_eq_left test] at pass
    subst a₁
    obtain ⟨held,fee⟩ := protected_cost (F:=bookAfter f p L) test ready.legal valid legal away dis live
    exact ⟨held,by simp [charge];omega⟩
  rw [Motion,ite_eq_right no] at pass
  exact RimDelete.combined rc ready law valid legal away dis live pass

theorem billed (e : Handoff.Extra) (initial : Stored D dir l r A B I start s.heap)
    (valid : Relay.Valid I wallet) (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (live : Match wallet a₀) (pass : Motion I d p L f wallet a₀ a₁) :
    ∃F new_ k j skipped t es loc e' time,Receipt I d p L f wallet F new_ k j skipped ∧
      (merger d).Runs (Handoff.wide s start wallet e) (Handoff.wide t loc new_ e') time
        (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Relay.Valid target_ new_ ∧ Law target_ F ∧ Table t.heap target_ loc F ∧ Match new_ a₁ ∧
      time+potential target_ F new_ a₁≤potential I f wallet a₀+9418*(1+L.length+(fresh_).length) := by
  obtain ⟨F,new_,k,j,skipped,t,es,loc,e',path,go,⟨reg,ready⟩,res,out,next_,law',fields⟩ :=
    runs e initial valid law tab arg root packet legal away dis private_
  obtain ⟨held,fee⟩ := combined path ready law valid legal away dis live pass
  exact ⟨F,new_,k,j,skipped,t,es,loc,e',_,path,go,⟨reg,ready⟩,res,out,next_,law',fields,held,by omega⟩

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
