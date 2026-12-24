module

public import DCH.Hull.ChartSlotPeelShelterServe
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! Arbitrarily many visible deletions telescope the initialization and visibility reserves. -/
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
variable {funds held leftCash rightCash reserve : ℕ}

namespace LinkedState

variable {a₀ b₀ : LinkedState hs ranks d frame node}
def Legal : Finset Point → List Point → Prop
  | _,[] => True
  | R,p::ps => p∈UpperChain R ∧ Legal (R.erase p) ps

def search : Finset Point → List Point → ℕ
  | _,[] => 0
  | R,p::ps => (pendingSet R p).card + search (R.erase p) ps

def outputLength : Finset Point → List Point → ℕ
  | _,[] => 0
  | R,p::ps => (packet R p).length + outputLength (R.erase p) ps

inductive Many (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (frame : Rows 6) (node : ℕ) :
    LinkedState hs ranks d frame node → List Point → LinkedState hs ranks d frame node →
    ℕ → ℕ → Prop
  | nil (a : LinkedState hs ranks d frame node) : Many hs ranks d frame node a [] a 0 a.mem.size
  | cons {a b c : LinkedState hs ranks d frame node} {p : Point} {ps : List Point} {cost peak work cap : ℕ}
      (one : Call a p b cost peak)
      (rest : Many hs ranks d frame node b ps c work cap) :
      Many hs ranks d frame node a (p::ps) c (cost+work) (max peak cap)

variable {ps : List Point}

theorem Many.start (run : Many hs ranks d frame node a₀ ps b₀ work i) : a₀.mem.size ≤ i := by
  cases run with
  | nil => exact le_rfl
  | cons one _ =>
    obtain ⟨x,_,_,_,_,_,_,head,_⟩ := one.execution
    exact head.input_size.trans (le_max_left ..)

private theorem cap_bound {t p q : ℕ} (peak : t≤p) (cap : t≤q) :
    400*max p q+400*t≤400*p+400*q := by
  rcases le_total p q with h|h
  · rw [max_eq_right h];omega
  rw [max_eq_left h];omega

private theorem combine {s t c n u v w p q f g x y z : ℕ}
    (peak : t≤p) (cap : t≤q)
    (first : c+y+13144*u+7700+400*p≤x+2240*f+400*s)
    (rest : w+z+13144*v+7700*n+400*q≤y+2240*g+400*t) :
    c+w+z+13144*(u+v)+7700*(n+1)+400*max p q≤x+2240*(f+g)+400*s := by
  generalize hm : max p q=m
  have le := cap_bound peak cap
  rw [hm] at le
  linarith only [first,rest,le]

theorem Many.bill (run : Many hs ranks d frame node a₀ ps b₀ work i) :
    work+b₀.funds+13144*outputLength a₀.lines ps+7700*ps.length+400*i ≤
      a₀.funds+2240*search a₀.lines ps+400*a₀.mem.size := by
  induction run with
  | nil => simp [search,outputLength]
  | @cons a b c p ps cost peak work cap one rest ih =>
    obtain ⟨x,_,_,_,_,_,_,head,_⟩ := one.execution
    have full : b.mem.size≤cap := rest.start
    have out : b.mem.size≤peak := head.output_size
    have pay := one.paid
    rw [one.erased] at ih
    rw [search,outputLength,List.length_cons]
    exact combine out full pay ih

theorem Many.result (run : Many hs ranks d frame node a₀ ps b₀ work i) :
    b₀.lines=a₀.lines\ps.toFinset ∧
      Kept a₀.H a₀.packed a₀.mate b₀.H b₀.packed b₀.mate := by
  induction run with
  | nil => exact ⟨by simp,Kept.refl ..⟩
  | cons one _ ih =>
    refine ⟨?_,one.retains.trans ih.2⟩
    rw [ih.1,one.erased]
    ext q
    simp
    tauto

theorem sequence (a : LinkedState hs ranks d frame node) (legal : Legal a.lines ps) :
    ∃b work peak,Many hs ranks d frame node a ps b work peak := by
  induction ps generalizing a with
  | nil => exact ⟨_,_,_,.nil a⟩
  | cons p ps ih =>
    rw [Legal] at legal
    obtain ⟨b,_,_,head⟩ := a.call legal.1
    obtain ⟨_,_,_,tail⟩ := ih b (head.erased.symm ▸ legal.2)
    exact ⟨_,_,_,.cons head tail⟩

end LinkedState

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
