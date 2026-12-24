module

public import DCH.JoinDelete.ExtractorRouteClimb
import Mathlib.Tactic

/-! Ordinary fork traversal with either orientation. The installed session supplies the required merger invariant. -/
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

/-- An ordinary fork may present its changing child on either side. -/
def form (d : Bool) (f g : Form) : Form :=
  if d then .branch false g f else .branch false f g

theorem wrap_valid (pre : Valid D x) (valid : a₀.tree.Valid layout) (fit : f.Fits true a₀.tree)
    (other : sib.Valid layout) (shape : g.Fits true sib)
    (dis : Disjoint a₀.store sib.store) (args : x.input=inputsAt d a₀.store sib.store) :
    (x.wrap d a₀ sib).tree.Valid layout ∧ (form d f g).Fits true (x.wrap d a₀ sib).tree := by
  refine ⟨(forkAt_valid ..).mpr ⟨valid,other,dis,?_⟩,?_⟩
  · change layout x.data (inputsAt d a₀.store sib.store) x.table
    rw [←args];exact pre.represented
  · cases d <;> simp [form,wrap,forkAt,Form.Fits,Form.RootOK,fit,shape]

theorem Step.lift_child (call : Step D x e u t i x' ans)
    (child : PaidAt live f a₀ e.point a₁ e.packet)
    (valid : a₀.tree.Valid layout) (fit : f.Fits true a₀.tree)
    (other : sib.Valid layout) (shape : g.Fits true sib)
    (sep : Disjoint a₀.store sib.store)
    (hit : e.point∈UpperChain (a₀.store∪sib.store))
    (layout_ : x.input=inputsAt e.side a₀.store sib.store)
    (ok : ∀q∈e.output x.input,live q=true) :
    PaidAt live (form e.side f g)
      (x.wrap e.side a₀ sib) e.point (x'.advance e.side a₁ sib e.packet ans) (e.output x.input) := by
  have pre : Valid D x := by
    obtain ⟨a,fields,z,run,_⟩ := call
    exact prior run.executed
  obtain ⟨ready,strong⟩ := wrap_valid pre valid fit other shape sep layout_
  have shapes := strong.weaken
  by_cases h : e.side=true
  · have main := call.propagate (a₀:=a₀) (a₁:=a₁) (f:=g) (g:=f) (live:=live) (sib:=sib)
    simp only [Form.side,h,↓reduceIte] at main
    rw [h] at ready shapes layout_ ⊢
    exact main child ready shapes hit layout_ ok
  · have main := call.propagate (a₀:=a₀) (a₁:=a₁) (f:=f) (g:=g) (live:=live) (sib:=sib)
    have off := Bool.eq_false_iff.mpr h
    simp only [Form.side,off,Bool.false_eq_true,↓reduceIte] at main
    rw [off] at ready shapes layout_ ⊢
    exact main child ready shapes hit layout_ ok


end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
