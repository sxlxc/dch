module

public import DCH.Unified.Merger.GuardWindowBridge.Routing
public import DCH.Unified.Merger.DirectLinks.Invariant
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Arc
open DCH.Merger.Publish
open DirectLinks (fieldAt at_read Linked DLL)
variable {h : Rows 10} {d : Directory} {J : Inputs} {loc : LocatorTable}

private theorem around {l r : List ℕ} {i : ℕ} {w : Word}
    (dll : DLL h 3 1 w (l ++ i::r)) :
    fieldAt h i 3 = Arena.front l.reverse w := by
  induction l generalizing w with
  | nil => exact dll.1
  | cons a l ih =>
    rw [ih dll.2.2,List.reverse_cons]
    cases l.reverse <;> rfl

private theorem source {xs ys : List DirectLinks.Site} {g : Bool} {p : Point}
    (legal : J.Legal) (lane : Linked h xs ys)
    (handles : xs.map DirectLinks.Site.addr = (J.side g).map loc.locate)
    (m : p ∈ J.side g) :
    ∃ prev, fieldAt h (loc.locate p) 3 = encode loc.locate prev ∧
      Previous (upperVertices (J.side g).toFinset) p prev := by
  obtain ⟨l,r,eq⟩ := List.append_of_mem m
  have dll := lane.1
  rw [handles,eq,List.map_append,List.map_cons] at dll
  have cut := (legal.side_canonical g).symm.trans eq
  refine ⟨l.getLast?,(around dll).trans ?_,previous_of_cut cut⟩
  rw [← List.map_reverse,encode,← List.head?_reverse]
  cases l.reverse <;> rfl

/-- Incidence information is needed only for mixed edges. The source
predecessor and its geometry come from the actual DirectLinks lanes. -/
structure Index (d : Directory) (J : Inputs) (loc : LocatorTable) (h : Rows 10) where
  lane : Bool → List DirectLinks.Site
  links : ∀ g, Linked h (lane g) (lane (!g))
  points : ∀ g, (lane g).map DirectLinks.Site.point = J.side g
  handles : ∀ g, (lane g).map DirectLinks.Site.addr = (J.side g).map loc.locate
  valid : loc.Valid J
  rows : ∀ p ∈ J.visible, ∃ (g : Bool) (r v : CertRefine.Row) (i : ℕ) (bridge : Option Point),
    p ∈ J.side g ∧ h.lookup (loc.locate p) = some r ∧ r 0 = .ptr (d.base p) ∧
    r 2 = .ptr i ∧ h.lookup i = some v ∧ v 5 = encode loc.locate bridge ∧
    ∀ q, bridge = some q ↔ Adjacent (upperVertices J.points) q p ∧ q ∉ J.side g

theorem Index.routes (a : Index d J loc h) (legal : J.Legal) : Routes d J loc h := by
  refine ⟨a.valid,?_⟩
  intro p m
  obtain ⟨g,r,v,i,b,inSide,lk,base,ptr,cache,port,mixed⟩ := a.rows p m
  obtain ⟨prev,addr,adj⟩ := source legal (a.links g) (a.handles g) inSide
  exact ⟨g,r,v,i,prev,b,inSide,lk,base,ptr,cache,(at_read lk _).symm.trans addr,adj,port,mixed⟩

end Arc

end DCH.Unified.Merger.GuardWindowBridge
