module

public import DCH.Hull.ChartSlotPeelShelterBank
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! The complete physical round with a separate debit for visits to skipped sibling vertices. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

open Parametric
open Outer (Block)


variable {L D : Rows 9} {n : ℕ} {out prior : Block rep} {z : Vertex}
  {Sound : Rows 9 → Rows 9 → Finset Point → Prop}


variable {l : Block rep}
open JoinDelete.Physical.JoinFork (extends_mem)
variable {work : ℕ} {xs : List (Finset Point)}

open Descent (Machine Untouched marker Search)
open Lift (Kept)
open SingletonEdit.Join (potential)
variable {src dst end_ : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {e : Destination hs ranks d p K}

open Upward (reports)

open Upward (price prepaid activation)
open JoinDelete.ReplyPath (remaining credit balance)
variable {coins : ℕ} {a₁ a₂ : ExtractorMove.Mem}

open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve before after : ℕ}
theorem Ascent.debits (run : Ascent hs ranks d p H S n T a₁ a₂ xs work coins) :
    coins≤392*activation xs ∧ ∃skip, T.card+skip≤S.card ∧
      work+2000*(packet S p).length+1100*n ≤
        2000*(packet T p).length+320*skip+4000*(reports p xs+n)+coins+1 := by
  induction run with
  | done => exact ⟨by simp [activation],0,le_rfl,by simp [reports];omega⟩
  | @more J n k bank w bad a b c ys v turn _ ih =>
    have bound := (Layer.skipped turn.receipt).2.2
    have shortcut := liable_le v bad
    obtain ⟨lim,skip,gap,bill⟩ := ih
    refine ⟨?_,bad.length+skip,by omega,?_⟩
    · change _ ≤ 392*((UpperChain v.lines).length+activation ys)
      rw [pendingCredit]
      change (if Online v.pair then 0 else 392*(UpperChain v.lines).length)+bank≤_
      split <;> omega
    change adaptiveCharge v bad+9+k+_+1100*(n+1)≤
      _+_+4000*((packet v.lines p).length+reports p ys+(n+1))+
        (pendingCredit v.pair+bank)+1
    rw [adaptiveCharge,fastCharge]
    omega

def linkedRound : Descent.Program := .seq 0 strike linkedUp

structure LinkedJourney (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (H : Rows 9)
    (node : ℕ) (x : Merger.Physical.Cell) (out : Block rep) (n : ℕ)
    (s u : Machine) (J : Rows 9) (xs : List (Finset Point)) (time coins funds : ℕ) : Prop where
  path : ∃t L K,∃e : Destination hs ranks d p K,∃ys work,
    Replaced hs ranks d p H node x n s t L e out.lines ∧
    LinkedDescent hs ranks d p K H node x n H .nil e out funds ∧
    CompletedAscent hs ranks d p out H node n e.scene.lines (caller t L) J ys work coins False funds
      (28000*((packet e.scene.lines p).length+1)) ∧
    xs=e.scene.lines::ys ∧ time=price n e.scene.lines p (7+work)
  output : Window d p out.lines node (Upward.output u J)
  clear : u.reg 8=.nil
  saved : Hands s u
  peak : u.size≤s.size+14*reports p xs
  installed : ∃Y fuel,InstalledTree hs ranks d J ((BlockState.primary hs).erase out p).ret node Y fuel ∧
    fuel+28000*(reports p xs+(n+1))+7*coins≤funds

theorem LinkedJourney.bill
    (run : LinkedJourney hs ranks d p H node x out n src dst J xs work coins funds) :
    xs.length=n+1 ∧ (∀U∈xs,p∈UpperChain U ∧ U⊆out.lines) ∧
    coins≤392*activation xs.tail ∧ ∃skip, skip≤out.lines.card ∧
    work+7000*remaining p xs+14000*(packet out.lines p).length ≤
      7000*balance xs+2240*skip+7*coins := by
  obtain ⟨t,L,K,e,ys,cost,_,_,sent,rfl,rfl⟩ := run.path
  obtain ⟨_,_,trace,_⟩ := sent.trace
  obtain ⟨len,sub,also⟩ := trace.path
  obtain ⟨lim,skips,gap,price_⟩ := trace.debits
  refine ⟨congrArg Nat.succ len,?_,lim,skips,by omega,?_⟩
  · intro U h
    rcases List.mem_cons.mp h with rfl|mem
    · exact ⟨e.scene.hit,sub⟩
    exact also U mem
  have paid := trace.credits
  have drop : credit (e.scene.lines.erase p)+4*((packet e.scene.lines p).length+1)=credit e.scene.lines :=
    JoinDelete.ReplyPath.release e.scene.hit
  change price _ _ _ _+7000*(credit (e.scene.lines.erase p)+remaining p ys)+_ ≤
    7000*(credit e.scene.lines+balance ys)+2240*skips+7*coins
  unfold price
  omega

theorem LinkedJourney.bound
    (run : LinkedJourney hs ranks d p H node x out n src dst J xs work coins funds) :
    work+7000*remaining p xs+14000*(packet out.lines p).length ≤ prepaid out.lines xs+2240*activation xs.tail := by
  obtain ⟨_,_,lim,skips,gap,price_⟩ := run.bill
  unfold prepaid
  have sub : activation xs.tail≤activation xs := by
    cases xs <;> simp [activation]
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
