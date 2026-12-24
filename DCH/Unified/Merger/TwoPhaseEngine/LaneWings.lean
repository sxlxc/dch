module
public import DCH.Unified.Merger.TwoPhaseEngine.ForkWindow
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay CertRefine Overlay
open scoped Classical

variable {T : Finset Point} {H : Finset Shortcut} {x : Data} {sd : Bool} {τ : Params}
  {f h : Heap} {v : ColumnRay.Window} {a : Point} {p q : Word}

def Wings (lane : List Loc) (v : ColumnRay.Window) :=
  ∃ mid, lane = v.left ++ mid ++ v.right

/-- The pivot bracket belongs to the clipped chain, but both exterior
scans run on the original lane, including every covered locator. -/
theorem expand_wings (lane : LaneAccess x sd f τ T) (sub : v.all ⊆ x.lane sd)
    (adj : Adjacent (ClippedChain T H) (v.l.eval τ) (v.r.eval τ))
    (br : Exact.Bracket τ v a) :
    ∃ u : ColumnRay.Window, Wings (x.lane sd) u ∧ u.all ⊆ x.lane sd ∧
      Adjacent (ClippedChain T H) (u.l.eval τ) (u.r.eval τ) ∧ Exact.Bracket τ u a := by
  obtain ⟨mid,pre,post,eq,_⟩ := lane.pin.between lane.chain
    (sub (a:=v.l) (by simp [Window.all,ColumnRay.Window.left]))
    (sub (a:=v.r) (by simp [Window.all,ColumnRay.Window.right])) adj.2.2.1
  let u : ColumnRay.Window := ⟨pre,v.l,v.r,post⟩
  have shape : x.lane sd = u.left ++ mid ++ u.right := by
    simpa [u,ColumnRay.Window.left,ColumnRay.Window.right] using eq
  have incl : u.all.Sublist (x.lane sd) := by
    rw [shape,List.append_assoc]
    exact (List.Sublist.refl u.left).append (List.sublist_append_right _ _)
  have sorted := upperChain_increasing T
  rw [←lane.chain.order,List.pairwise_map] at sorted
  exact ⟨u,⟨mid,shape⟩,incl.subset,adj,sorted.sublist incl,br.left,br.right⟩

open Direct
theorem Wings.paths (wings : Wings (x.lane sd) v) (pin : PinnedLane x f sd) (explicit : PinnedLane.Explicit x f sd) :
    Path f true .nil (.ptr v.l.addr) (samples x sd true v.left) ∧
    Path f false .nil (.ptr v.r.addr) (samples x sd false v.right) := by
  obtain ⟨mid,eq⟩ := wings
  have a := (pin.backward (xs:=[]) (vs:=v.left) (ys:=mid ++ v.right)
    (by simpa [List.append_assoc] using eq)).1
  have b := pin.forward (xs:=v.left ++ mid) (vs:=v.right) (ys:=[]) (by simpa using eq)
  rw [explicit.samples (show v.left ⊆ x.lane sd from by
    rw [eq];intro u m;simp [m])] at a
  rw [explicit.samples (show v.right ⊆ x.lane sd from by
    rw [eq];intro u m;simp [m])] at b
  have end_ : last v.left = .ptr v.l.addr := by
    simp [last,ColumnRay.Window.left,List.getLast?_append,DCH.Unified.JoinDelete.optPtr]
  rw [List.nil_append,end_] at a
  rw [List.append_nil] at b
  exact ⟨a,b⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
