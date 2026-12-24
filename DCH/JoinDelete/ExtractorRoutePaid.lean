module

public import DCH.JoinDelete.ExtractorRouteCredit
public import DCH.JoinDelete.PaidFork
import Mathlib.Tactic

/-! Link a live report from the resident books to the checked Join–Delete budget and energy proof. -/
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

variable {a₀ a₁ : TraversalState Cache} {f g : Form} {live : Point → Bool}
  {x' : Site} {ans : CallResult Cache} {sib : Node Cache}
abbrev PaidAt (live : Point → Bool) (f : Form) := Paid ops live f layout credit cap_

private theorem clean {Q : PhysicalStep Cache} (ok : ∀p∈L,live p=true)
    (s : TraversalState Cache) (acc : List Point) :
    CleanRun Q live s L acc s (L.reverse++acc) L.length 0 0 := by
  induction L generalizing acc with
  | nil => exact .nil
  | cons p L ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact .keep (ok _ List.mem_cons_self) (ih (fun _ m => ok _ (.tail _ m)) _)

/-- A logical traversal certificate for an ordinary fork with no marked
point in this interval. The physical packet already has the required order. -/
theorem paid_of_live
    (path : PathRun ops (PaidAt live f) (PaidAt live g) a₀ p a₁ L)
    (valid : a₀.tree.Valid layout) (fit : (Form.branch false f g).Fits false a₀.tree)
    (hit : p∈UpperChain a₀.store) (post : a₁.tree.Valid layout)
    (report : L=newlyVisible a₀.store a₁.store) (ok : ∀q∈L,live q=true) :
    PaidAt live (.branch false f g) a₀ p a₁ L := by
  have raw := raw_finished spec valid fit hit post path report
  have shape : (Form.branch false f g).Fits true a₁.tree := by
    have prior := raw.fits
    cases eq : a₁.tree <;> simp [eq,Form.Fits,Form.RootOK] at prior ⊢
    exact prior
  have step : CheckedRun.atForm ops live (.branch false f g) a₀ p a₁ L := by
    refine .finish (project_paid_path path) (v:=L.length) (d:=0) (g:=0) ?_
      (.keep (by cases a₁.tree <;> simp [Form.Needs]))
    simpa using clean (Q:=PathRun ops (CheckedRun.atForm ops live f)
      (CheckedRun.atForm ops live g)) ok a₁ []
  have dead : deadCount live L=0 := by
    have nil : (L.filter fun q => !live q)=[] := List.filter_eq_nil_iff.mpr
      (fun q hq => by simp [ok q hq])
    simp [deadCount,nil]
  have delta := raw.energy
  rw [dead,mul_zero,add_zero] at delta
  have len := count_partition live L
  rw [dead,add_zero] at len
  rw [len] at delta
  exact ⟨step,post,shape,⟨hit,raw.shrink,report ▸ ok⟩,report,raw.budget,delta⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
