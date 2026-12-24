module
public import DCH.Unified.Merger.DisjointCoreWindow.HistoricalBracket
public import DCH.Unified.Merger.DisjointCore.ArchiveSpacing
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

variable (w : Guarded τ S V T H L ss us v l r own)

def Guarded.Spacing :=
  SpliceView.SpacedOn V H (fields w.pair.archive.certs w.pair.archive.equalities)
    (forwardZone S V H) ∧
  SpliceView.SpacedOn S L (fields w.pair.back.selections w.pair.back.crossings)
    (reverseZone S V H)

/-- All other geometric fields are forced by the old archive and the splice. -/
theorem Guarded.fringe_iff :
    Nonempty (FringeInput w.faces.part w.pair.back v l r T) ↔ w.Spacing := by
  constructor
  · rintro ⟨h⟩
    exact ⟨h.spaced,h.reverseSpaced⟩
  rintro ⟨fw,bw⟩
  have dom (x) (hx : x ∈ Icc w.faces.p.point.1 w.faces.q.point.1) :=
    w.faces.domains x ⟨w.faces.part.before.order.trans hx.1,hx.2.trans w.faces.part.after.order⟩
  exact ⟨⟨w.facts.valid,w.facts.west,w.facts.east,w.faces.low,w.faces.high,
    w.faces.first,w.faces.last,w.facts.oldGP,w.facts.oldDis,w.facts.gp,w.facts.dis,
    w.facts.cuts,w.facts.rev,w.facts.shrink,dom,own,w.facts.owned,w.facts.separate,
    w.pair.archive.apart,fw,w.pair.archive.reverse_apart w.pair.back,bw,
    w.pair.archive.reverse_marks w.pair.back w.pair.range,
    w.pair.archive.reverse_markers w.pair.back w.pair.strip.forward w.facts.cuts w.facts.rev
      (fun _ m => (w.pair.strip.domains _ m).1)⟩⟩

open Exchange
open DCH.JoinDelete.Physical (Directory)

variable {I J : Inputs} {K G : Finset Point} {x : Data} {b flip : Bool} {p : Point}
  {xs : List Point} {u : Name} {a : Anchors} {lo hi : Loc} {D : Directory}
  {root cost : ℕ} {h : Heap}

theorem plain_origins (τ : Params) (x : Data) (d : Bool) :
    archiveOrigins τ (plain x d) =
      archiveOrigins τ ((x.archive d).filter fun z => z.owner.isNone) := by
  ext p
  simp [archiveOrigins,plain]

theorem Guarded.spaced_of_core (g : GuardAt τ I J K G b x a lo hi v)
    (cert : Certificate τ (painted τ I K) x)
    (same : (painted τ I K).side (!b) = (painted τ J G).side (!b)) : g.Spacing := by
  have fw := (cert.directions (!b)).spaced
  have bw := (cert.directions b).spaced
  rw [Bool.not_not,same] at fw
  rw [same] at bw
  let P := g.pair
  constructor
  · apply fw.on_sites P.strip P.range P.archive
    rw [← names_inside]
    simp only [SiteEnd.names,List.toFinset_nil,Finset.union_empty]
    rw [← plain_origins]
    exact names_origins (P.ordinary.imp fun _ _ m => m.low)
  obtain ⟨s,_,swap⟩ := Exchange.turn P.strip.toGeometry P.archive P.back P.strip.lo P.strip.hi
  apply (P.strip.flip.spacing P.back swap.selections.1).mp
  refine bw.on_sites P.strip.flip ?_ s ?_
  · rw [P.strip.lo,P.strip.hi]
    exact P.reverseRange
  rw [swap.selections.1,← names_outside]
  rw [← plain_origins]
  exact names_origins (P.opposite.imp fun _ _ m => m.low)

/-- The witness uses the live archive, the physical pivot and its two
neighbors. No execution of the edit or choice of a later heap is needed. -/
theorem Guarded.fringe_of_core (rep : CoreRep D root I K u cost h)
    (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ τ in levels, ∃ x a lo hi, (∃ base tab, LiveGraph x root base h tab) ∧
      Logical x I K u ∧ DisjointCoreFront.Neighbors x b a lo hi ∧ a.pivot.addr = u p ∧
      (painted τ I K).side (!b) = (painted τ J G).side (!b) ∧
      ∃ view : SpliceView, view.old = TieBookWrapper.winner τ I K p ∧
        view.fresh = (packet flip b xs).map (TaggedPoint.eval τ) ∧
        ∃ g : GuardAt τ I J K G b x a lo hi view,
          Nonempty (FringeInput g.faces.part g.pair.back view (lo.eval τ) (hi.eval τ)
            ((painted τ J G).side b).toFinset) := by
  obtain ⟨x,j,tab,a,lo,hi,live,logic,_,_,addr,_,_,point,near⟩ := core_neighbors rep edit
  have pivot (t) : a.pivot.eval t = TieBookWrapper.winner t I K p := by
    rw [Loc.eval,point,TieBookWrapper.winner,Function.comp_apply,Tie.key,edit.pivot.2.1]
    cases b <;> by_cases m : p ∈ K <;> simp [real,TaggedPoint.eval,Tie.mark,m]
  have guard : ∀ᶠ τ in levels, Bracketed τ I J K G b flip p xs x a lo hi := by
    refine bracketed_of_history live.graph logic edit ?_ (Eventually.of_forall pivot)
    filter_upwards [logic.cert,edit.geometry] with t cert call
    obtain ⟨step,gone,_⟩ := call
    rw [← pivot t] at step gone
    exact makeView (cert.directions b) near.span step gone
  filter_upwards [logic.cert,guard] with τ cert window
  obtain ⟨same,view,old,fresh,⟨g⟩⟩ := window
  exact ⟨x,a,lo,hi,⟨j,tab,live⟩,logic,near,addr,same,view,old,fresh,g,
    g.fringe_iff.mpr (g.spaced_of_core cert same)⟩

end DCH.Unified.Merger.DisjointCoreWindow.History

namespace DCH.Unified.Merger.DisjointCore.CoreRep

alias fringe_exists := DisjointCoreWindow.History.Guarded.fringe_of_core

end DCH.Unified.Merger.DisjointCore.CoreRep
