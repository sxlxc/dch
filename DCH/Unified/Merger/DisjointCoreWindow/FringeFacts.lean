module
public import DCH.Unified.Merger.DisjointCoreWindow.EditGeometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}
variable {z y : Store R_win 10} {core g : Heap} {gone : Finset Cut}

open Historical Overlay
variable {data : Data} {zs : List SiteData} {u' : Name} {flip : Bool}

structure FringeFacts (S V T : Finset Point) (H L : Finset Shortcut) (view : SpliceView)
    (left right : Point) (own : SpliceView.AnchorOwners view) : Prop where
  valid : view.Valid V T
  west : view.leftEnd = some left
  east : view.rightEnd = some right
  oldGP : GeneralPosition (S ∪ V : Finset Point)
  oldDis : Disjoint S V
  gp : GeneralPosition (S ∪ T : Finset Point)
  dis : Disjoint S T
  cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure V)
  rev : ∀ k ∈ L, k.Local (upperClosure V) (upperClosure S)
  shrink : upperClosure T ⊆ upperClosure V
  owned : own.Correct H
  separate : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V))

def restrictOwner (H : Finset Shortcut) (o : Option Shortcut) :=
  o.filter fun k => decide (k ∈ H)

def restrictOwners {view : SpliceView} (H : Finset Shortcut) (o : SpliceView.AnchorOwners view) :
    SpliceView.AnchorOwners view :=
  ⟨restrictOwner H o.left,restrictOwner H o.center,restrictOwner H o.right⟩

theorem restrict_correct {view : SpliceView} {H L : Finset Shortcut}
    {o : SpliceView.AnchorOwners view} (old : o.Correct L) (sub : H ⊆ L) :
    (restrictOwners H o).Correct H := by
  have one {u : Option Shortcut} {p : Point} (hit : (MarkedVertex.mk p u).Valid L) :
      (MarkedVertex.mk p (restrictOwner H u)).Valid H := by
    intro k
    change restrictOwner H u = some k ↔ _
    have eq : restrictOwner H u = some k ↔ u = some k ∧ k ∈ H := by
      cases u with
      | none => simp [restrictOwner]
      | some j => simp [restrictOwner]
    rw [eq]
    exact ⟨fun h => ⟨h.2,((hit k).mp h.1).2⟩,
      fun h => ⟨(hit k).mpr ⟨sub h.1,h.2⟩,h.1⟩⟩
  exact ⟨one old.1,one old.2.1,one old.2.2⟩

theorem EditSides.fringeFacts
    (out : EditSides r I J K G b flip p xs u u' f x data a lo hi zs v t)
    (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ τ in levels, ∃ view, view.old = a.pivot.eval τ ∧
      view.fresh = (packet flip b xs).map (TaggedPoint.eval τ) ∧
      FringeFacts ((painted τ J G).side (!b)).toFinset ((painted τ I K).side b).toFinset
        ((painted τ J G).side b).toFinset (data.family τ b) (data.family τ (!b)) view
        (lo.eval τ) (hi.eval τ) (restrictOwners (data.family τ b) (owners x τ lo a.pivot hi view)) := by
  obtain ⟨_,graph⟩ := PacketSite.edit_graph out
  obtain ⟨⟨_,logic⟩,hist⟩ := out.history
  filter_upwards [hist,out.routed.exact,logic.geometry,TieBookWrapper.padded edit.pivot.2.2.2 G,
    edit_stationary_iff edit] with τ model geo before new_ unchanged
  obtain ⟨view,test,fresh⟩ := model
  obtain ⟨old,cert,_⟩ := before
  have same := (unchanged (!b)).mpr rfl
  have sub (d) : data.family τ d ⊆ x.family τ d := fun k m =>
    (((geo d).1.exactFamily k).mp m).1
  have own := owners_correct graph test.direction test.lane test.left test.old test.right
  refine ⟨view,test.old,fresh,test.valid,test.left,test.right,?_,?_,?_,?_,?_,?_,(geo b).1.shrink,
    restrict_correct own (sub b),fun _ m _ n e => test.direction.apart (sub b m) (sub b n) e⟩
  · rw [← same]
    cases b
    · rw [Finset.union_comm];exact old.general
    exact old.general
  · rw [← same]
    cases b
    · exact old.apart.symm
    exact old.apart
  · cases b
    · rw [Finset.union_comm];exact new_.general
    exact new_.general
  · cases b
    · exact new_.apart.symm
    exact new_.apart
  · intro k m
    rw [← same]
    exact (test.direction.active k (sub b m)).2
  intro k m
  have loc := ((cert.directions (!b)).active k (sub _ m)).2
  rw [Bool.not_not,same] at loc
  exact loc

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
