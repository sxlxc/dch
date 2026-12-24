module

public import DCH.Hull.ChartSlotPeelShelterPaid
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! The initial account is paid for by the very join that allocates the two caches. -/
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
variable {r : Block rep}

def joinCredit (S : Finset Point) := 7000*credit S+2744*(UpperChain S).length

theorem joinCredit_bound (hs : Merger.Spec op rep φ C)
    (left : Present l) (right : Present r) (dis : Disjoint l.lines r.lines) :
    let z := (BlockState.primary hs).join l r
    joinCredit (l.lines∪r.lines)≤56000*(l.weight+r.weight)+1372*z.time := by
  have tick := (Wire.full_charge hs left right dis).2
  have bound := JoinDelete.ReplyPath.upper (l.lines∪r.lines)
  have n : (l.lines∪r.lines).card≤l.weight+r.weight :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add l.fit r.fit)
  unfold joinCredit
  omega

theorem join_installed (hs : Merger.Spec op rep φ C) (s : Store 16 9)
    (left : Present l) (right : Present r) (dis : Disjoint l.lines r.lines)
    (lhs : InstalledTree hs ranks d s.heap l i A leftCash)
    (rhs : InstalledTree hs ranks d s.heap r j B rightCash)
    (balanced : l.weight=r.weight)
    (first : s.reg 12=.ptr i) (second : s.reg 15=.ptr j) :
    let z := (BlockState.primary hs).join l r
    ∃ t root Y funds,
      join.Runs s t (134*z.time) (s.size+3*z.time) ∧
      Extends s.heap t.heap ∧ t.reg 13=.ptr root ∧ Present z.ret ∧
      InstalledTree hs ranks d t.heap z.ret root Y funds ∧
      134*z.time+funds≤leftCash+rightCash+1506*z.time+56000*(l.weight+r.weight) := by
  let a := lhs.family.current
  let b := rhs.family.current
  obtain ⟨t,child,leaf,root,run,⟨q,setup⟩,ext,top,_,_,present,_⟩ :=
    create_installed hs s left right dis (a.rootAt rfl) (b.rootAt rfl) first second
  have live : At d t.heap (l.lines∪r.lines) root q.fork.upper :=
    ⟨q.parent.level,q.currentImage.upperHull,Option.map_eq_some_iff.mpr ⟨_,q.parent.data,rfl⟩,
      paths q a.hull b.hull a.vertical b.vertical⟩
  refine ⟨t,root,_,_,run,ext,top,present,InstalledTree.join q lhs rhs dis live setup balanced,?_⟩
  have initial := joinCredit_bound hs left right dis
  unfold joinCredit at initial
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
