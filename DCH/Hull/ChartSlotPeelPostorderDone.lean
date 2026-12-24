module

public import DCH.Hull.ChartSlotPeelPostorderAccount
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
theorem Returned.keep (out : Returned frame addr d ps)
    (held : Retains frame fr used) (away : ∀p∈ps,addr p∉used)
    (same : ∀p∈ps,e_.base p=d.base p) : Returned fr addr e_ ps := by
  intro x hx
  obtain ⟨r,h,v⟩ := out x hx
  rw [same x hx]
  exact ⟨r,(held.off _ (away _ hx)).trans h,v⟩

theorem Returned.tip {base slot : ℕ} (top : Top frame (addr p) node prev (.ptr base))
    (d : JoinDelete.Physical.Directory) :
    Returned frame addr (withLeaf d p node base slot) [p] := by
  intro x hx
  rw [List.mem_singleton] at hx
  subst x
  obtain ⟨r,h,_,_,a⟩ := top.read
  exact ⟨r,h,by simpa [withLeaf] using a⟩

def Completed (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (H : Rows 9) (m : Rows 6) (mate : ℕ → ℕ)
    (frame : Rows 6) (addr : Point → ℕ) (src : Machine)
    (n : ℕ) (ps : List Point) (prev tail : Word) (j : ℕ) (cells : Finset ℕ) :=
  ∃u k J next f,∃e : JoinDelete.Physical.Directory,∃b : Block rep,
    ∃node Y funds base cost peak,
      Partial src u cost peak ∧ src.size≤peak ∧ u.size≤peak ∧
      Descent.Ready u J next k f ∧ Kept H m mate J k next ∧ Lift.Closed J ∧
      Extends H J ∧ Retains frame f cells ∧
      Top f j node prev base ∧ Control u tail (.ptr j) ∧ u.reg 4=.ptr node ∧
      InstalledTree hs ranks e J b node Y funds ∧ Present b ∧
      b.lines=ps.toFinset ∧ b.weight=2^n ∧
      (∀p∉ps,e.base p=d.base p) ∧ Returned f addr e ps ∧
      Paid hs n b funds cost peak src.size

theorem complete_tip (hs : Merger.Spec op rep φ C) (d : JoinDelete.Physical.Directory)
    (ok : Descent.Ready src H mate m frame) (closed : Lift.Closed H) (old : ranks⊆H.keys)
    (control : Control src (.ptr (addr p)) prev)
    (cmd : Entry frame (addr p) (.scalar p.1) (.scalar p.2) tail) :
    Completed hs ranks d H m mate frame addr src 0 [p] prev tail (addr p) {addr p} := by
  obtain ⟨u,k,J,next,f,node,base,slot,run,ready_,kept,closed_,more,ret,top,pos,root,tree⟩ :=
    run_tip hs d ok closed old control cmd
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,Partial.of_step control.command control.zero run,
    run.input_size,run.output_size,ready_,kept,closed_,more,ret,top,pos,root,tree,present_leaf hs p,
    ?_,(BlockState.primary hs).leaf_weight p,?_,Returned.tip top d,Paid.singleton hs p _⟩
  · simpa using (show ((BlockState.primary hs).singleton p).ret.lines={p} from
      (BlockState.primary hs).leaf_set p)
  intro x hx
  exact Function.update_of_ne (by simpa using hx) _ _


end Postorder
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
