module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinAccess
import Mathlib.Tactic

/-! An unchanged exterior column admits the same lane lookup, or the immediate successor of the right guard. -/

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
open Excursion (tags)
variable {x y : Data} {base : Heap} {v w : Loc} {ls rs : Tip.Register} {i : ℕ}
  {F : Loc → Loc} {l r l' r' : List Loc} {A : Inputs} {c : Columns}


def ExteriorPoint (job : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (d : Bool) (v : Loc) :=
  d = b → (v.eval τ).1 < (job.lo.eval τ).1 ∨ (job.hi.eval τ).1 < (v.eval τ).1

theorem exterior_mem {vs a : List Loc} {u : Loc}
    (ord : Selective.Increasing τ vs) (cut : vs = l ++ u :: (a ++ w :: r))
    (m : v ∈ vs) (away : (v.eval τ).1 < (u.eval τ).1 ∨ (w.eval τ).1 < (v.eval τ).1) :
    v ∈ l ++ r := by
  rw [cut] at ord m
  obtain ⟨_,tail,_⟩ := List.pairwise_append.mp ord
  obtain ⟨first,rest⟩ := List.pairwise_cons.mp tail
  obtain ⟨_,_,across⟩ := List.pairwise_append.mp rest
  have lt := first _ (List.mem_append_right a List.mem_cons_self)
  rw [List.mem_append]
  rcases List.mem_append.mp m with h | ht
  · exact .inl h
  rcases List.mem_cons.mp ht with rfl | h
  · exact ((away.resolve_left (lt_irrefl _)).asymm lt).elim
  rcases List.mem_append.mp h with h | h'
  · exact ((away.resolve_left (first _ (List.mem_append_left _ h)).not_gt).asymm
      (across _ h _ List.mem_cons_self)).elim
  rcases List.mem_cons.mp h' with rfl | hr
  · exact ((away.resolve_right (lt_irrefl _)).asymm lt).elim
  exact .inr hr

theorem Stable.access (st : Stable job (Relabel.loc (Excursion.tags ls rs)) l r)
    (graph : Graph x i base)
    (lane : ∀ d, x.lane d = (job.data.lane d).map (Relabel.loc (Excursion.tags ls rs)))
    (ord : Selective.Increasing τ (job.x.lane b))
    (ord' : Selective.Increasing τ (x.lane b))
    (m : v ∈ job.x.lane d ∨ v ∈ job.data.lane d)
    (away : ExteriorPoint job τ d v) :
    let M := Relabel.loc (Excursion.tags ls rs)
    v ∈ job.x.lane d ∧ v ∈ job.data.lane d ∧ v ≠ job.a.pivot ∧
    (Enabled job.x v → Enabled x (M v)) ∧
    (Enabled x (M v) → Enabled job.x v ∨ (d = b ∧ Extra job.hi v r ∧ (M job.hi).shortcut ≠ job.hi.shortcut)) := by
  obtain ⟨_,_,_,live,_⟩ := (before job).physical
  have mem : job.a.pivot ∈ job.x.lane b := by simp [st.past]
  by_cases eq : d = b
  · subst d
    rw [Selective.Increasing,lane,List.pairwise_map] at ord'
    have now : Selective.Increasing τ (job.data.lane b) := ord'
    have out : v ∈ l ++ r := by
      rcases m with a|a
      · exact exterior_mem (a:=[job.a.pivot]) ord st.past a (away rfl)
      exact exterior_mem (a:=job.vs) now (by simp [st.now]) a (away rfl)
    have mv : v ∈ job.x.lane b := by simp [st.past];simp at out;tauto
    have mv' : v ∈ job.data.lane b := by simp [st.now];simp at out;tauto
    have diff : v ≠ job.a.pivot := by
      intro e
      rw [e] at away
      rw [st.past] at ord
      obtain ⟨_,tail,_⟩ := List.pairwise_append.mp ord
      obtain ⟨lt,nxt⟩ := List.pairwise_cons.mp tail
      exact (away rfl).elim (lt _ List.mem_cons_self).not_gt
        ((List.pairwise_cons.mp nxt).1 _ List.mem_cons_self).not_gt
    refine ⟨mv,mv',diff,?_⟩
    rcases List.mem_append.mp out with left|right
    · have go := common_start (F:=Relabel.loc (Excursion.tags ls rs)) live.graph graph st.past
        (r':=(job.lo::(job.vs ++ job.hi::r)).map (Relabel.loc (Excursion.tags ls rs)))
        (by simp [lane,st.now]) (fun _ mw => st.quiet _ (List.mem_append_left _ mw)) left
      exact ⟨go.mp,fun en => .inl (go.mpr en)⟩
    obtain ⟨go,back⟩ := common_end live.graph graph (d:=b) (l:=l++[job.lo,job.a.pivot])
      (l':=((l++[job.lo])++job.vs).map (Relabel.loc (Excursion.tags ls rs)))
      (by simp [st.past]) (by simp [lane,st.now])
      (fun _ mw => st.quiet _ (List.mem_append_right _ mw)) st.shrinks right
    exact ⟨go,fun en => (back en).imp_right fun e => ⟨rfl,e⟩⟩
  have alt : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  subst d
  rw [job.post.model.other,or_self] at m
  have diff : v ≠ job.a.pivot := fun h => eq ((DisjointCoreFront.lane_side live.graph m).symm.trans
    (by rw [h];exact DisjointCoreFront.lane_side live.graph mem))
  have go := common_start live.graph graph (d:=!b) (r:=[]) (r':=[]) (List.append_nil _).symm
    (by simp [lane,job.post.model.other]) st.other m
  exact ⟨m,job.post.model.other.symm ▸ m,diff,go.mp,fun en => .inl (go.mpr en)⟩

end PinCourse
end DCH.Unified.Merger.PhysMergerFinal.Finish
