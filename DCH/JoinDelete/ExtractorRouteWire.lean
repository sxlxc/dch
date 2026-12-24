module

public import DCH.JoinDelete.ExtractorRouteFetch
import Mathlib.Tactic

/-! Creation time and live space include attaching both locator lists to the point bases. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Routed
open ForkPath.Borrowed.Compact
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open Books (ResidentState)
open History
open Zig

local notation "cap_" => bound Books.rate
variable {s : Cache} {g : Point → ℕ} {π : Equiv.Perm ℕ}
  {a : CallResult ResidentState}

open ExtractorMove (Local)
variable {D : Physical.Directory} {h : Storage} {dir l r i : ℕ}
  {u t : Local} {w z : History.State} {b : Port.Store}
  {book : LocatorTable} {e : Request} {fields : Port.Table a.state}

variable {k : Storage} {x : Cell} {xs A B : List Cell} {es : List Item}
open ExtractorInstall (cacheRows ready_copy)
open ForkPath.Borrowed

namespace Site
variable {x y : Site}

variable {m n n' k' : Mem} {thirdRoot N V l' r' : ℕ} {R U S : Finset Point}
  {init₀ init₁ : CallResult Cache} {slots : Point → List ℕ}
local notation "init_" => Initialized D m l r thirdRoot S R U N V n n' x y init₀ init₁
local notation "wired_" => Wired D m l r thirdRoot S R U N V slots n n' k' x y init₀ init₁
local notation "lowSite_" => (x.movedTo k'.heap)
local notation "topSite_" => (y.movedTo k'.heap)

def setupTime (a b : CallResult Cache) (A B : List Cell) :=
  a.time+1+3+1+b.time+1+(32*(A.length+B.length)+53)

def footprint (m n k : Mem) (x y : Site) (a b : CallResult Cache) :=
  max (startSpace m n x a b) (k.size+ops.space x.data+ops.space y.data)

structure Wired (D : Physical.Directory) (m : Mem) (l r thirdRoot : ℕ)
    (S R U : Finset Point) (N V : ℕ) (slots : Point → List ℕ)
    (n n' k : Mem) (x y : Site) (a b : CallResult Cache) : Prop where
  init : Initialized D m l r thirdRoot S R U N V n n' x y a b
  links : ∃l' r' A B,Attached D m.heap (x.movedTo n'.heap) y n' l' r' (S∪R) U A B slots k ∧
    setupTime a b A B+potential (x.movedTo k.heap) (y.movedTo k.heap)≤
      (birthRate Books.rate+64)*(1+N+V)
  peak : footprint m n k x y a b≤m.size+(startCap Books.rate+4)*(1+N+V)

private theorem wired_space {r a h s₀ s₁ n v z t k : ℕ}
    (pre : a≤h+startCap r*(1+n+v))
    (live : s₀≤bound r*(1+n)) (live' : s₁≤bound r*(1+(t+v)))
    (old : z≤h+3*n+4) (size : k≤z+3*(t+v)+4) (count : t≤n) :
    max a (k+s₀+s₁)≤h+(startCap r+4)*(1+n+v) := by
  have left := live.trans (Nat.mul_le_mul_left _ (show 1+n≤1+n+v by omega))
  have right := live'.trans (Nat.mul_le_mul_left _ (show 1+(t+v)≤1+n+v by omega))
  rw [Nat.add_mul]
  rw [startCap,Nat.add_mul,Nat.mul_assoc] at pre ⊢
  omega

theorem Initialized.wire (init : init_) (prior : Earlier D m.heap (S∪R) U slots) :
    ∃k', Wired D m l r thirdRoot S R U N V slots n n' k' x y init₀ init₁ := by
  obtain ⟨l',r',A,B,levels,na,nb⟩ := init.levels
  obtain ⟨k',attached⟩ := levels.attach prior
  refine ⟨k',init,⟨l',r',A,B,attached,?_⟩,?_⟩
  · have pay : init₀.time+3+init₁.time+potential (x.movedTo k'.heap) (y.movedTo k'.heap)≤
        birthRate Books.rate*(1+N+V) := init.deposit
    rw [setupTime,Nat.add_mul]
    omega
  · obtain ⟨_,_,_,_,child,_,parent_⟩ := init.run
    rw [footprint,attached.size]
    exact wired_space init.space child.live parent_.live child.size parent_.size child.count

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
