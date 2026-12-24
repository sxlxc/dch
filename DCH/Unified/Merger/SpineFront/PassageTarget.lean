module
public import DCH.Unified.Merger.SpineFront.PassageRows
import Mathlib.Tactic

/-! Every marker on the new lane addresses a surviving cut, including markers carried only by new packet vertices. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open DisjointCoreCreate.Bridge Extract CutList

open SymbolicApply
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x y : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc} {c z : Cut}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)
  (out : Forecast x y I J K G b flip a lo hi xs vs)

include post out

theorem Forecast.targets (edit : PerturbedEdit I K b p xs J G flip)
    (pts : vs.map Loc.point = packet flip b xs)
    (marked : ∃ us : List Loc, vs = us.map (assigned x lo a.pivot hi)) :
    ∀ d, ∀ v ∈ y.lane d, ∀ i ∈ v.shortcut, ∃ k ∈ y.cuts d, k.addr = i := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨us,marked⟩ := marked
  obtain ⟨τ,cert,win,expr,model,pad⟩ := (post.logical.cert.and
    ((post.decision edit).1.and ((post.decision edit).2.and
      (out.exact.and (TieBookWrapper.padded edit.pivot.2.2.2 G))))).exists
  intro d v mv i hit
  have old (m : v ∈ x.lane d) : ∃ c ∈ x.cuts d, c.addr = i ∧ Above τ c v.point := by
    have mem := live.graph.shortcut _ (inAll m) i hit
    rw [lane_side live.graph m] at mem
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp mem
    exact ⟨c,mc,rfl,((cert.directions d).owners _ m _ mc).mp hit⟩
  obtain ⟨c,mc,addr,k,ev,high⟩ : ∃ c ∈ x.cuts d, c.addr = i ∧ Above τ c v.point := by
    by_cases e : d = b
    · subst d
      by_cases fresh : v ∈ vs
      · have mq : v.point ∈ packet flip b xs := pts ▸ List.mem_map_of_mem fresh
        rw [marked] at fresh
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp fresh
        have won := assigned_iff.mp hit
        let test := fun z : ℕ × SymbolicApply.SymShortcut => SymbolicApply.strictlyAbove w.point z.2
        change ((candidates x lo a.pivot hi).find? test).elim Word.nil (fun z => .ptr z.1) = _ at won
        cases e : (candidates x lo a.pivot hi).find? test with
        | none => simp [e] at won
        | some pair =>
          obtain ⟨j,q⟩ := pair
          obtain ⟨c,mc,eq⟩ := candidate_origin live.graph (anchor_lane post.near)
            (List.mem_of_find?_eq_some e)
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          simp only [e,Option.elim_some,Word.ptr.injEq] at won
          exact ⟨c,mc,won,(win _ mq _ mc).mp (by rw [won];exact assigned_iff.mp hit)⟩
      obtain ⟨_,_,span,now⟩ := out.span
      apply old
      simp [now] at mv;simp [span];tauto
    have other : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
    apply old;rw [other,out.other] at mv;rw [other];exact mv
  have keep : c ∈ retainedCuts x b (obsolete x b a lo hi flip xs) d := by
    unfold retainedCuts
    split
    next e =>
      subst d
      refine List.mem_filter.mpr ⟨mc,decide_eq_true ?_⟩
      rw [expr]
      intro m
      obtain ⟨_,q,eval,off⟩ := Finset.mem_filter.mp m
      cases Option.some.inj (ev.symm.trans eval)
      apply off
      refine ⟨v.eval τ,?_,high⟩
      rw [←mem_upperChain,←pad.legal.side_canonical,←(model b).2.1]
      exact List.mem_map_of_mem mv
    exact mc
  have m := List.mem_map_of_mem (f:=fun z : Cut => (z.addr,z.left,z.right)) keep
  rw [←out.retained] at m
  obtain ⟨z,mz,eq⟩ := List.mem_map.mp m
  exact ⟨z,mz,(Prod.mk.inj eq).1.trans addr⟩

end DCH.Unified.Merger.SpineFront
