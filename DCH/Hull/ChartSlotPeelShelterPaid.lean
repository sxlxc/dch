module

public import DCH.Hull.ChartSlotPeelShelterForward
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! The complete tree balance is restored on the same execution, including every untouched sibling. -/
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
def pendingSet (R : Finset Point) (p : Point) :=
  if ∀q∈R,q∈vertexFinset R then ∅ else outstanding R p

theorem pending_subset : pendingSet S p⊆outstanding S p := by
  unfold pendingSet
  split <;> simp

theorem due_here {bad : List Point} {q : Point}
    (bill : Compact.Zig.Trim.Receipt v.before v.side p (packet v.chosen.lines p) bad)
    (sub : v.lines⊆S) (hq : q∈liable v bad) : q∈pendingSet S p := by
  unfold liable at hq
  split at hq
  · contradiction
  next ne =>
    unfold pendingSet
    split
    next all_ =>
      exact False.elim (ne (no_concealed
        (fun x hx => JoinDelete.visible_in_child sub hx (all_ _ (sub hx)))))
    exact above_skip bill sub hq

theorem Ascent.tight (run : Ascent hs ranks d p H S n T a₁ a₂ xs work coins) :
    ∃skip : List Point,skip.Nodup ∧ (∀q∈skip,q∈pendingSet S p ∧ q∉T) ∧
      work+2000*(packet S p).length+1100*n ≤
        2000*(packet T p).length+320*skip.length+3200*reports p xs+3900*n+coins+1 := by
  induction run with
  | done => exact ⟨[],List.nodup_nil,by simp,by simp [reports];omega⟩
  | @more J n k bank w bad a b c ys v turn rest ih =>
    obtain ⟨nd,sub,_⟩ := Layer.skipped turn.receipt
    obtain ⟨skip,unique,mem,bill⟩ := ih
    have apart : Disjoint v.chosen.lines v.other.lines := by
      unfold Layer.chosen Layer.other
      cases v.side
      · exact v.apart
      · exact v.apart.symm
    have chosen : v.chosen.lines⊆v.lines := by rw [←v.sides]; exact Finset.subset_union_left
    have other : v.other.lines⊆v.lines := by rw [←v.sides]; exact Finset.subset_union_right
    have le : (liable v bad).Sublist bad := by unfold liable;split <;> simp
    refine ⟨liable v bad++skip,List.nodup_append.mpr ⟨le.nodup nd,unique,?_⟩,?_,?_⟩
    · intro q hq a ha eq
      subst a
      exact (mem q ha).2 (other (sub q (le.subset hq)))
    · intro q hq
      rcases List.mem_append.mp hq with h|h
      · exact ⟨due_here turn.receipt rest.path.2.1 h,fun yes =>
          Finset.disjoint_left.mp apart yes (sub q (le.subset h))⟩
      exact ⟨(mem q h).1,fun yes => (mem q h).2 (chosen yes)⟩
    change adaptiveCharge v bad+9+k+_+1100*(n+1)≤
      _+320*(liable v bad++skip).length+3200*((packet v.lines p).length+reports p ys)+3900*(n+1)+
        (pendingCredit v.pair+bank)+1
    rw [adaptiveCharge,fastCharge,List.length_append]
    omega

theorem LinkedShipment.charged
    (res : LinkedShipment hs ranks d p H node x out n src dst J xs work coins funds) :
    ∃Y fuel,InstalledTree hs ranks d J ((BlockState.primary hs).erase out p).ret node Y fuel ∧
      ∃skip : List Point,skip.Nodup ∧ (∀q∈skip,q∈pendingSet out.lines p) ∧
      work+fuel+13944*(packet out.lines p).length+5600*reports p xs+7700*(n+1)
        ≤funds+2240*skip.length := by
  obtain ⟨Y,fuel,post,due⟩ := res.installed
  obtain ⟨_,_,_,journey,_,_,rfl⟩ := res.stage
  obtain ⟨t,L,K,e,ys,cost,_,_,sent,rfl,rfl⟩ := journey.path
  obtain ⟨_,_,trace,_⟩ := sent.trace
  obtain ⟨skip,nd,mem,price_⟩ := trace.tight
  refine ⟨Y,fuel,post,skip,nd,?_,?_⟩
  · exact fun _ hq => (mem _ hq).1
  simp only [price,reports,List.map_cons,List.sum_cons] at due price_ ⊢
  omega

theorem LinkedShipment.paid
    (res : LinkedShipment hs ranks d p H node x out n src dst J xs work coins funds) :
    ∃Y fuel,InstalledTree hs ranks d J ((BlockState.primary hs).erase out p).ret node Y fuel ∧
      ∃skip : List Point,skip.Nodup ∧ (∀q∈skip,q∈out.lines.erase p) ∧
      work+fuel+13944*(packet out.lines p).length+5600*reports p xs+7700*(n+1)
        ≤funds+2240*skip.length := by
  obtain ⟨Y,fuel,post,skip,nd,mem,due⟩ := res.charged
  exact ⟨Y,fuel,post,skip,nd,fun _ hq => (Finset.mem_filter.mp (pending_subset (mem _ hq))).1,due⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
