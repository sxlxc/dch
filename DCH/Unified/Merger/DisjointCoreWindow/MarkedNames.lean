module
public import DCH.Unified.Merger.DisjointCoreWindow.MarkedQueue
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

theorem marked_names
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (post : AfterLink x a lo hi xs s t (scrubIncident v (tab a.pivot)) w (saved ∪ f))
    (sp : Split t.heap core (retained x a ∪ (saved ∪ f)))
    (part : Split z.heap g (retained x a ∪ (saved ∪ f))) (clip : Clipped r x b gone t z core g)
    (empty : gone.Nonempty → xs = [])
    (model : CleanSplice D r I K u cost b p xs J G false pkt h f x a lo hi y) :
    ∃ u', LaneNames I J G b false p xs u u' x a lo hi z.heap := by
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  obtain ⟨l,r',span,cur⟩ := model.plan.current
  obtain ⟨_,link⟩ := post.linked
  obtain ⟨_,vs,_,o,pts,embed,_⟩ := link.result
  rw [model.plan.side] at pts
  let marked := vs.map (assigned x lo a.pivot hi)
  refine ⟨patchName I u false marked,?_,by simp,model.plan.other,
    l,r',marked,span,pts,?_,cur _ pts,?_,by simp⟩
  · intro q mq ne
    obtain ⟨d,md,pt,addr⟩ := prep.logic.names q mq
    have diff : d ≠ a.pivot := by
      intro eq;rw [eq,prep.point] at pt;exact ne (congrArg TaggedPoint.pt pt.symm)
    obtain ⟨_,_,⟨_,rd,_⟩,_⟩ := marked_live st post sp part clip (mem_remaining.mpr ⟨inAll md,diff⟩)
    have same : patchName I u false marked q = u q := by simp [patchName,mq]
    exact ⟨same,by rw [same,← addr];exact Finmap.mem_of_lookup_eq_some rd⟩
  · intro d m
    have none : gone = ∅ := by
      by_contra ne
      rw [empty (Finset.nonempty_iff_ne_empty.mpr ne)] at pts
      have nil : marked = [] := by simpa [packet,marked] using pts
      simp [nil] at m
    rw [clip.unchanged none]
    obtain ⟨_,_,⟨_,rd,_⟩,_⟩ := Live.embed embed (o.live (.inr m))
    exact Finmap.mem_of_lookup_eq_some rd
  intro q mq fresh
  have hit : real ∅ b q ∈ marked.map Loc.point := by
    rw [show marked.map Loc.point = _ from pts]
    exact List.mem_map_of_mem mq
  obtain ⟨d,md,pt⟩ := List.mem_map.mp hit
  have m : ∃ v ∈ marked, v.point.pt = q := ⟨d,md,by rw [pt];rfl⟩
  exact ⟨m.choose,m.choose_spec.1,m.choose_spec.2,by simp [patchName,fresh,m]⟩

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
