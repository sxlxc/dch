module

public import DCH.Hull.ChartSlotPeelPostorderRows
public import DCH.Hull.ChartSlotPeelMintPair
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! A single postfix stream on six-word rows builds arbitrarily deep primary trees.
Each entry uses its last three words for the result pointer, the stack link and the base handle. -/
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

open Peeling
variable {r : Block rep} {src_ dst_ : Lift.Host 16}
local notation "indexJoin" => Prepare.Operand.Index.join

variable {a₀ b₀ : LinkedState hs ranks d frame node}

namespace Postorder
open Descent (Fragment Program)
open Cleanup (frame_read)
variable {p q : Point} {ps qs : List Point} {fr : Rows 6}
  {row : Slot.Row} {tail prev : Word} {peak cost len level : ℕ}
variable {idx lhs rhs : ℕ} {cells used : Finset ℕ} {addr : Point → ℕ}
    {e_ : JoinDelete.Physical.Directory}
open LinkedState (Many Legal outputLength search)
theorem encode (frame : Rows 6) (tail : Word) (nd : ps.Nodup) (len : ps.length=2^n) :
    ∃f cells addr i j,Added frame f cells ∧ Tape f addr n ps i tail j cells := by
  induction n generalizing frame tail ps with
  | zero =>
    rw [pow_zero] at len
    obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp len
    obtain ⟨f,i,added,entry⟩ := attach frame (.scalar p.1) (.scalar p.2) tail
    exact ⟨f,{i},fun _ => i,i,i,added,.tip entry⟩
  | succ n ih =>
    let xs := ps.take (2^n)
    let ys := ps.drop (2^n)
    have cut : xs++ys=ps := List.take_append_drop _ _
    have xl : xs.length=2^n := by simp [xs,len,pow_succ]
    have yl : ys.length=2^n := by rw [←cut,List.length_append,xl] at len;rw [pow_succ] at len;omega
    rw [←cut] at nd ⊢
    obtain ⟨left,right,sep⟩ := List.nodup_append.mp nd
    obtain ⟨base,k,slot,entry⟩ := attach frame .nil .nil tail
    obtain ⟨middle,V,a,j,y,two,rhs⟩ := ih base (.ptr k) right yl
    obtain ⟨final_,U,b,i,x,one,lhs⟩ := ih middle (.ptr j) left xl
    have rest := two.next one
    have union := slot.next rest
    rw [Finset.union_comm V U,Finset.singleton_union] at union
    let addr := fun z => if z∈xs then b z else a z
    have first : Tape final_ addr n xs i (.ptr j) x U :=
      lhs.transfer (by intro z h;simp [addr,h]) (fun _ _ => rfl)
    have second : Tape final_ addr n ys j (.ptr k) y V :=
      rhs.transfer (by
        intro z h
        have off : z∉xs := fun hx => sep z hx z h rfl
        simp [addr,off]) (fun z h => one.2.2 _ (two.here h))
    have member : k∈base.keys := slot.here (Finset.mem_singleton_self _)
    have fresh : k∉U∪V := by rw [Finset.union_comm];exact Finset.disjoint_left.mp rest.2.1 member
    obtain ⟨r,hit,links⟩ := entry.read
    exact ⟨_,_,_,_,_,union,.fork first second
      (Disjoint.mono_left two.here one.2.1).symm fresh ⟨r,(rest.2.2 _ member).trans hit,links⟩⟩

theorem exists_tape (nd : ps.Nodup) (len : ps.length=2^n) :
    ∃f addr i j,Tape f addr n ps i .nil j f.keys := by
  obtain ⟨f,cells,addr,i,j,new_,tape⟩ := encode ∅ .nil nd len
  have eq : f.keys=cells := by simpa using new_.1
  exact ⟨f,addr,i,j,eq.symm ▸ tape⟩


end Postorder
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
