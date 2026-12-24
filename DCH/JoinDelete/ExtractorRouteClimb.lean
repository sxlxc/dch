module

public import DCH.JoinDelete.ExtractorRoutePaid
import Mathlib.Tactic

/-! Use the actual answer state and the exact returned clock in a Join–Delete upward step. The parent locator table comes from the physical session. -/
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

def table (x : Site) := named x.current x.manager x.slots

def wrap (x : Site) (d : Bool) (a : TraversalState Cache) (sib : Node Cache) :
    TraversalState Cache :=
  ⟨forkAt d a.tree sib x.data x.table,a.mergerTime,a.mergerUnits⟩

def advance (x : Site) (d : Bool) (a : TraversalState Cache) (sib : Node Cache)
    (L : List Point) (ans : CallResult Cache) : TraversalState Cache :=
  ⟨forkAt d a.tree sib x.data x.table,a.mergerTime+ans.time,
    a.mergerUnits+(1+L.length+ans.output.length)⟩

theorem Step.path (call : Step D x e u t i x' ans)
    (child : PaidAt live (Form.side e.side f g) a₀ e.point a₁ e.packet)
    (sib : Node Cache) :
    PathRun ops (PaidAt live f) (PaidAt live g)
      (x.wrap e.side a₀ sib) e.point (x'.advance e.side a₁ sib e.packet ans) (e.output x.input) := by
  have decoded : ans.output.map (ops.read ans.state)=(e.output x.input).map some := by
    obtain ⟨a,fields,z,act,_⟩ := call
    exact act.decoded
  have path : sideStep e.side (PaidAt live f) (PaidAt live g) a₀ e.point a₁ e.packet := by
    cases eq : e.side <;> rw [eq] at child <;> exact child
  have output := call.valid.2.1
  unfold advance
  rw [←output]
  exact .up (d:=e.side) path call.public.1 decoded x'.table

theorem Step.propagate (call : Step D x e u t i x' ans)
    (child : PaidAt live (Form.side e.side f g) a₀ e.point a₁ e.packet)
    (valid : (x.wrap e.side a₀ sib).tree.Valid layout)
    (fit : (Form.branch false f g).Fits false (x.wrap e.side a₀ sib).tree)
    (hit : e.point∈UpperChain (a₀.store∪sib.store))
    (layout_ : x.input=inputsAt e.side a₀.store sib.store)
    (ok : ∀q∈e.output x.input,live q=true) :
    PaidAt live (.branch false f g)
      (x.wrap e.side a₀ sib) e.point (x'.advance e.side a₁ sib e.packet ans) (e.output x.input) := by
  have done_ := child.2
  have gone := done_.clean.removal
  have own := upperVertices_subset _ (mem_upperChain.mp done_.clean.visible)
  have eq : e.next x.input=inputsAt e.side a₁.store sib.store := by
    rw [Request.next,layout_,done_.report]
    exact (gone.legal_call e.side hit own).2
  have args := call.valid.2.2.1.trans eq
  apply paid_of_live (call.path child sib) valid fit _ _ _ ok
  · simpa only [wrap,TraversalState.store,forkAt_store] using hit
  · obtain ⟨_,sibOk,apart,_⟩ := (forkAt_valid ..).mp valid
    exact (forkAt_valid ..).mpr ⟨done_.valid,sibOk,apart.mono_left gone.subset,
      by unfold TraversalState.store at args;rw [←args];exact call.valid.1.represented⟩
  · rw [Request.output,eq,layout_,Inputs.report,inputsAt_visible,inputsAt_visible]
    simp only [wrap,advance,TraversalState.store,forkAt_store,newlyVisible]
    rfl

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
