module
public import DCH.Unified.Merger.SpineFront.GuardChoice
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)

variable {y : Data} {vs us : List Loc} {d : Bool} {c : Cut}
  (out : Forecast x y I J K G b flip a lo hi xs vs)

include post
theorem PostSlab.only_color (marked : vs = us.map (assigned x lo a.pivot hi))
    (absent : a.pivot.shortcut = none)
    (west : lo.shortcut = none ∨ lo.shortcut = some c.addr)
    (east : hi.shortcut = none ∨ hi.shortcut = some c.addr) :
    ∀ v ∈ vs, v.shortcut ≠ none → v.shortcut = some c.addr := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  subst vs
  intro v mv ne
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp mv
  obtain ⟨i,hit⟩ := Option.ne_none_iff_exists'.mp ne
  have win := assigned_iff.mp hit
  let test := fun z : ℕ × SymbolicApply.SymShortcut => SymbolicApply.strictlyAbove w.point z.2
  change ((candidates x lo a.pivot hi).find? test).elim Word.nil (fun z => .ptr z.1) = _ at win
  cases e : (candidates x lo a.pivot hi).find? test with
  | none => simp [e] at win
  | some pair =>
    simp only [e,Option.elim_some,Word.ptr.injEq] at win
    have eq {z : Loc} (m : z ∈ [lo,a.pivot,hi]) (q : choiceOf x z = some pair)
        (ok : z.shortcut = none ∨ z.shortcut = some c.addr) : pair.1 = c.addr := by
      have same := choice_word live.graph (inAll (anchor_lane post.near m))
      rw [q] at same
      rcases ok with off|on
      · simp [CutList.word,optPtr,off] at same
      rw [on] at same
      exact Word.ptr.inj same
    have same : pair.1 = c.addr := by
      rcases original (List.mem_of_find?_eq_some e) with q|q|q
      · exact eq (by simp) q west
      · exact eq (by simp) q (.inl absent)
      exact eq (by simp) q east
    rwa [←same,win]

include out
omit post in
theorem Forecast.persist {v : Loc} (mv : v ∈ x.lane d) (ne : v ≠ a.pivot) :
    v ∈ y.lane d := by
  obtain ⟨pre,tail,span,now⟩ := out.span
  by_cases eq : d = b
  · subst d;simp [span] at mv;simp [now];tauto
  have other : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  rw [other,out.other,←other];exact mv

theorem Forecast.off (edit : PerturbedEdit I K b p xs J G flip)
    (pts : vs.map Loc.point = packet flip b xs) : a.pivot.point ∉ (y.lane b).map Loc.point := by
  obtain ⟨pre,tail,span,now⟩ := out.span
  have nd := simple_source post.logical b
  rw [show x.lane b = (pre ++ [lo]) ++ a.pivot :: hi :: tail by simp [span],List.map_append,
    List.map_cons] at nd
  obtain ⟨_,suffix,dis⟩ := List.nodup_append.mp nd
  rw [now,List.map_append,List.map_append,pts]
  intro hit
  rcases List.mem_append.mp hit with hit|hit
  · rcases List.mem_append.mp hit with m|m
    · exact dis _ m _ List.mem_cons_self rfl
    obtain ⟨τ,_,gone,_⟩ := edit.geometry.exists
    have point : a.pivot.eval τ = TieBookWrapper.winner τ I K p := by
      rw [Loc.eval,post.point edit,TieBookWrapper.winner,Function.comp_apply,Tie.key,edit.pivot.2.1]
      cases b <;> by_cases m : p ∈ K <;> simp [real,TaggedPoint.eval,Tie.mark,m]
    rw [←point] at gone
    exact gone (List.mem_map_of_mem m)
  exact (List.nodup_cons.mp suffix).1 hit

end DCH.Unified.Merger.SpineFront
