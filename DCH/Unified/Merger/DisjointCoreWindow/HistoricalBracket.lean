module
public import DCH.Unified.Merger.DisjointCoreWindow.HistoricalGuards
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.History
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open Overlay Historical Set GuardIndex CutList Filter
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {v : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners v}

structure Guarded (τ : Params) (S V T : Finset Point) (H L : Finset Shortcut)
    (ss us : List SiteData) (v : SpliceView) (l r : Point) (own : SpliceView.AnchorOwners v) where
  pair : Pair τ S V H L ss us
  faces : Guards pair v l r T
  facts : FringeFacts S V T H L v l r own

abbrev GuardAt (τ : Params) (I J : Inputs) (K G : Finset Point) (b : Bool)
    (x : Data) (a : Anchors) (lo hi : Loc) (view : SpliceView) :=
  Guarded τ ((painted τ J G).side (!b)).toFinset ((painted τ I K).side b).toFinset
    ((painted τ J G).side b).toFinset (x.family τ b) (x.family τ (!b)) (plain x (!b))
    (plain x b) view (lo.eval τ) (hi.eval τ) (owners x τ lo a.pivot hi view)

variable {I J : Inputs} {K G : Finset Point} {x data : Data} {b flip : Bool} {p : Point}
  {xs : List Point} {u u' : Name} {a : Anchors} {lo hi : Loc} {zs : List SiteData}
  {s t : Store R_win 10} {f : Heap} {root : ℕ}

def Bracketed (τ : Params) (I J : Inputs) (K G : Finset Point) (b flip : Bool)
    (p : Point) (xs : List Point) (x : Data) (a : Anchors) (lo hi : Loc) :=
  (painted τ I K).side (!b) = (painted τ J G).side (!b) ∧
  ∃ view : SpliceView, view.old = TieBookWrapper.winner τ I K p ∧
    view.fresh = (packet flip b xs).map (TaggedPoint.eval τ) ∧
    Nonempty (GuardAt τ I J K G b x a lo hi view)

theorem bracketed_of_history {g : Heap} (graph : Graph x root g) (logic : Logical x I K u)
    (edit : PerturbedEdit I K b p xs J G flip)
    (hist : ∀ᶠ τ in levels, ∃ view,
      TestCase x b a lo hi τ (painted τ I K) ((painted τ J G).side b).toFinset view ∧
      view.fresh = (packet flip b xs).map (TaggedPoint.eval τ))
    (pivot : ∀ᶠ τ in levels, a.pivot.eval τ = TieBookWrapper.winner τ I K p) :
    ∀ᶠ τ in levels, Bracketed τ I J K G b flip p xs x a lo hi := by
  filter_upwards [hist,from_logical logic b,edit_stationary_iff edit,
    flanks logic.legal edit.pivot.1 K b,edit.geometry,pivot,
    TieBookWrapper.padded edit.pivot.2.2.2 G] with τ past pair same guards call eq pad
  obtain ⟨view,test,fresh⟩ := past
  obtain ⟨step,_⟩ := call
  obtain ⟨P⟩ := pair
  have station := (same (!b)).mpr rfl
  have old := test.old.trans eq
  have shown : view.old ∈ upperVertices (((painted τ I K).side (!b)).toFinset ∪
      ((painted τ I K).side b).toFinset : Finset Point) := by
    rw [old]
    cases b
    · rw [Finset.union_comm];exact mem_upperChain.mp step.edit.exposed
    exact mem_upperChain.mp step.edit.exposed
  rw [←old] at guards
  obtain ⟨faces⟩ := P.guards test.valid test.left test.right shown
    (guards.enclose test.valid test.left test.right)
  refine ⟨station,view,old,fresh,?_⟩
  unfold GuardAt
  rw [←station]
  refine ⟨⟨P,faces,test.valid,test.left,test.right,P.strip.gp,P.strip.dis,?_,?_,
    P.strip.front,P.strip.back,ticket_shrink step b,
    owners_correct graph test.direction test.lane test.left test.old test.right,
    test.direction.apart⟩⟩
  · rw [station]
    cases b
    · rw [Finset.union_comm];exact pad.general
    exact pad.general
  rw [station]
  cases b
  · exact pad.apart.symm
  exact pad.apart

theorem bracketed (out : EditWindow root I J K G b flip p xs u u' f x data a lo hi zs s t)
    (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ τ in levels, Bracketed τ I J K G b flip p xs x a lo hi := by
  obtain ⟨_,graph⟩ := PacketSite.edit_graph out.edit
  obtain ⟨⟨_,logic⟩,hist⟩ := out.edit.history
  exact bracketed_of_history graph logic edit hist (out.edit.pivot_eval edit)

end DCH.Unified.Merger.DisjointCoreWindow.History
