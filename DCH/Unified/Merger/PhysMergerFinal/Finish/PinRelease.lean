module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinMargin
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutAssess
public import DCH.Unified.Merger.PhysMergerFinal.Finish.WestRelease
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexLanes
public import DCH.Unified.Merger.DisjointCoreCreate.FindOrder
import Mathlib.Tactic

/-! A tip replacement can clear old labels only at one of the two old edited neighbors. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open SpineCore.Init TwoPhaseEngine Overlay Historical PhysMergerStep Set
namespace PinCourse
variable {d : Bool} {z : SiteData} {τ : Params}

open DisjointCoreCreate
open Excursion (release tags)
variable {v : Loc} {ls rs reg : Tip.Register} {east : Bool} {l r : List Loc}

theorem released (old : Chords job.x b) (ass : Shorten.Assessed job east reg)
    (m : v ∈ job.data.all)
    (gone : release reg v) : v ∈ job.data.lane b ∧
      ∀ l r, job.x.lane b = l ++ job.lo :: job.a.pivot :: job.hi :: r →
        job.data.lane b = (l ++ [job.lo]) ++ job.vs ++ job.hi :: r → v ∉ l ++ r := by
  obtain ⟨⟨i,hit,mark⟩,key⟩ := gone
  obtain ⟨c,a,z,w,_,e,_,place,k,_⟩ := ass.hit i hit
  obtain rfl := Indexing.address_inj job (inAll place.live) m (Word.ptr.inj (k.symm.trans key))
  refine ⟨place.live,?_⟩
  intro l r span now mem
  have past : w ∈ job.x.lane b := by simp [span];simp at mem;tauto
  obtain ⟨q,mq,tip,addr⟩ := (ass.seen.2 i).mp hit
  obtain ⟨_,_,_,live,_⟩ := (before job).physical
  obtain ⟨t,⟨ctx,_⟩,model⟩ := (job.ordered.and (models (before job).logical)).exists
  have mc := suspect_mem mq
  have side := DisjointCoreFront.lane_side live.graph past
  have hitq : q ∈ linkedCut job.x w := (linked_iff live.graph
    (by rw [side];exact mc)).mpr (mark.trans (congrArg some addr.symm))
  have inside := (linked_interval live.graph (ctx.cert.directions b)
    model.pad.legal old mc past).mp hitq
  have ord := Selective.increasing model b
  rw [span] at ord
  obtain ⟨_,tail,across⟩ := List.pairwise_append.mp ord
  obtain ⟨τ,ord',run⟩ := place.bracket.run.exists
  have guard : Tip.guard job east ∈ job.x.lane b := by cases east <;> simp [Tip.guard,span]
  have guard' : Tip.guard job east ∈ job.data.lane b := by cases east <;> simp [Tip.guard,now]
  have g : (Tip.guard job east).shortcut = some c.addr := by
    rw [←linked_addr live.graph (inAll guard),e]
    change (suspect job east).map Cut.addr = _
    rw [show suspect job east = some q from mq]
    exact congrArg some addr
  have good := (run _ guard').mp g
  have ord'' := ord'
  rw [now] at ord''
  cases east
  · have edge : Bridge.Consecutive (job.data.lane b) w z := place.edge
    have ge : (job.lo.eval τ).1 ≤ (w.eval τ).1 := Find.before ord' edge guard' good.2
    rcases List.mem_append.mp mem with ml|mr
    · exact ge.not_gt ((List.pairwise_append.mp
        (List.pairwise_append.mp (List.pairwise_append.mp ord'').1).1).2.2 _ ml _ List.mem_cons_self)
    change q.right.point = _ at tip
    have lt := (List.pairwise_cons.mp (List.pairwise_cons.mp tail).2).1 w (.tail _ mr)
    exact lt.not_ge (by simpa only [Loc.eval,tip] using inside.2.le)
  have edge : Bridge.Consecutive (job.data.lane b) a w := place.edge
  have le : (w.eval τ).1 ≤ (job.hi.eval τ).1 := Find.after_ ord' edge guard' good.1
  rcases List.mem_append.mp mem with ml|mr
  · change q.left.point = _ at tip
    exact (across w ml _ (.tail _ List.mem_cons_self)).not_ge
      (by simpa only [Loc.eval,tip] using inside.1.le)
  exact le.not_gt ((List.pairwise_cons.mp (List.pairwise_append.mp ord'').2.1).1 _ mr)

structure Stable (job : Work root I J K G u b flip p xs h f src out)
    (F : Loc → Loc) (l r : List Loc) : Prop where
  past : job.x.lane b = l ++ job.lo :: job.a.pivot :: job.hi :: r
  now : job.data.lane b = (l ++ [job.lo]) ++ job.vs ++ job.hi :: r
  quiet : ∀ v ∈ l ++ r, (F v).shortcut = v.shortcut
  other : ∀ v ∈ job.x.lane (!b), (F v).shortcut = v.shortcut
  shrinks : (F job.hi).shortcut = none ∨ (F job.hi).shortcut = job.hi.shortcut

theorem stable (old : Chords job.x b) (left : Shorten.Assessed job false ls)
    (right : Shorten.Assessed job true rs) :
    ∃ l r, Stable job (Relabel.loc (tags ls rs)) l r := by
  obtain ⟨l,r,span,now⟩ := job.post.model.span
  refine ⟨l,r,span,now,?_,?_,?_⟩
  · intro v mv
    have mv' : v ∈ job.data.lane b := by simp [now];simp at mv;tauto
    have no : ¬ (release ls v ∨ release rs v) := by
      rintro (g|g)
      · exact (released old left (inAll mv') g).2 _ _ span now mv
      exact (released old right (inAll mv') g).2 _ _ span now mv
    simp only [Relabel.loc,Excursion.tags,ite_eq_right no]
  · intro v mv
    rw [←job.post.model.other] at mv
    have bad (m : v ∈ job.data.lane b) : False :=
      (Bool.not_eq_self b).mp ((Indexing.loc_side job mv).symm.trans (Indexing.loc_side job m))
    have no : ¬ (release ls v ∨ release rs v) := by
      rintro (g|g)
      · exact bad (released old left (inAll mv) g).1
      exact bad (released old right (inAll mv) g).1
    simp only [Relabel.loc,Excursion.tags,ite_eq_right no]
  simp only [Relabel.loc,Excursion.tags]
  split <;> simp

end PinCourse
end DCH.Unified.Merger.PhysMergerFinal.Finish
