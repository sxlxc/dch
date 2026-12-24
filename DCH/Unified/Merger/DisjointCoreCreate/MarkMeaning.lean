module
public import DCH.Unified.Merger.DisjointCoreCreate.MarkOrder
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

namespace Mark

variable {vs : List Loc} {cs : List Cut} {ws : Writes} {flag : Bool} {key : Loc → ℝ}

theorem Trace.correct (a : Trace flag vs cs ws)
    (con : ∀ {x y : Loc}, x.point = y.point → key x = key y)
    (sorted : vs.Pairwise (fun x y => key x < key y)) (on : Active key flag vs cs) :
    ∀ v ∈ vs, ∀ c ∈ cs, (v,c) ∈ ws ↔ key c.left < key v ∧ key v < key c.right := by
  induction a with
  | done => simp
  | @skip v vs c cs ws _ rest ih =>
    obtain ⟨lt,ord⟩ := List.pairwise_cons.mp sorted
    intro u m d n
    rcases List.mem_cons.mp m with rfl|m
    · exact front_free con lt rest (rest.left n)
    exact ih ord (inactive _ _ _) u m d n
  | @enter v vs c cs ws eq rest ih =>
    obtain ⟨lt,ord⟩ := List.pairwise_cons.mp sorted
    intro u m d n
    rcases List.mem_cons.mp m with m|m
    · subst u
      rcases List.mem_cons.mp n with rfl|n
      · constructor
        · intro h;exact (lt_irrefl _ (lt _ (rest.mem h).1)).elim
        intro h;exact (h.1.ne (con eq).symm).elim
      exact front_free con lt rest (rest.later n)
    exact ih ord (start (by rw [← con eq];exact lt)) u m d n
  | @mark v vs c cs ws _ rest ih =>
    obtain ⟨lt,ord⟩ := List.pairwise_cons.mp sorted
    have pre := on c cs rfl rfl
    intro u m d n
    rcases List.mem_cons.mp m with m|m
    · subst u
      by_cases eq : d = c
      · subst d
        exact iff_of_true List.mem_cons_self ⟨pre _ List.mem_cons_self,before con lt rest.right⟩
      rw [List.mem_cons,or_iff_right (fun z => eq (congrArg Prod.snd z))]
      exact front_free con lt rest (rest.later ((List.mem_cons.mp n).resolve_left eq))
    have ne : u ≠ v := fun z => (lt _ m).ne (congrArg key z.symm)
    rw [List.mem_cons,or_iff_right (fun z => ne (congrArg Prod.fst z))]
    exact ih ord (start (fun _ h => pre _ (.tail _ h))) u m d n
  | @leave v vs c cs ws eq rest ih =>
    obtain ⟨lt,ord⟩ := List.pairwise_cons.mp sorted
    intro u m d n
    rcases List.mem_cons.mp n with n|n
    · subst d
      have ge : key c.right ≤ key u := by
        rw [← con eq]
        rcases List.mem_cons.mp m with rfl|m
        · exact le_rfl
        exact (lt _ m).le
      constructor
      · intro hit
        have left := before con lt (rest.left (rest.mem hit).2)
        have right := on c cs rfl rfl _ List.mem_cons_self
        exact (left.asymm right).elim
      intro e;exact (e.2.not_ge ge).elim
    rcases List.mem_cons.mp m with m|m
    · subst u;exact front_free con lt rest (rest.left n)
    exact ih ord (inactive _ _ _) u m d n

end Mark
end DCH.Unified.Merger.DisjointCoreCreate
