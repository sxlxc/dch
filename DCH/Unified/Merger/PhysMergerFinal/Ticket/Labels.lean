module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.EventOutput
import Mathlib.Tactic

/-! An injection from event rows to dividers gives a single labeling function for descending event lists. Only the two guard contacts can be reused. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open scoped Classical
set_option maxHeartbeats 800000

open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open GuardWindowBridge Schedule DisjointCoreBack PerturbCmp Set

variable {τ : Params} {A B : Inputs} {xs : List Event} {ps : List Point} {l r : ℝ}

def Labeled (τ : Params) (z : Point) (item : Event) :=
  Emit.key item = .ptr item.query.sep ∧ z.1 = item.query.z.evalX τ

theorem labels (rows : ps.Forall₂ (Labeled τ) xs) (nd : (dividers xs).Nodup) :
    ∃ f, xs.map (Emit.label f) = ps ∧
      ∀ item ∈ xs, Emit.key item = .ptr item.query.sep ∧
        (Emit.label f item).1 = item.query.z.evalX τ := by
  induction rows with
  | nil => exact ⟨fun _ => (0,0),rfl,by simp⟩
  | @cons z item ps xs hd _ ih =>
    obtain ⟨off,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨f,eq,tail⟩ := ih rest
    let g := Function.update f (.ptr item.query.sep) z
    have first : Emit.label g item = z := by rw [Emit.label,hd.1];exact Function.update_self _ _ _
    have other (y : Event) (m : y ∈ xs) : Emit.label g y = Emit.label f y := by
      have ne : y.query.sep ≠ item.query.sep := fun eq => off (List.mem_map.mpr ⟨_,m,eq⟩)
      rw [Emit.label,Emit.label,(tail y m).1]
      exact Function.update_of_ne (mt Word.ptr.inj ne) _ _
    refine ⟨g,?_,?_⟩
    · rw [List.map_cons,first,←eq,List.map_congr_left other]
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · rw [first];exact hd
    rw [other _ m];exact tail _ m

theorem marks_occurrences (rows : ps.Forall₂ (Labeled τ) xs)
    (nd : (dividers xs).Nodup) (desc : ps.Pairwise (fun a b => b.1 < a.1))
    (new : B.equalities \ A.equalities ⊆ {z | z ∈ ps})
    (all : ∀ z ∈ ps, z ∈ B.equalities)
    (prior : List Point) (cap : prior.length ≤ 6)
    (old : ∀ z ∈ ps, z ∈ A.equalities → z ∈ prior) :
    Emit.Occurrences xs τ A B := by
  obtain ⟨f,eq,loc⟩ := labels rows nd
  let prev := ps.toFinset.filter fun z => z ∈ A.equalities
  have trace (x : Event) (m : x ∈ xs) : Emit.label f x ∈ ps :=
    eq ▸ List.mem_map_of_mem m
  have sorted : xs.Pairwise (fun a b => (Emit.label f b).1 < (Emit.label f a).1) :=
    List.pairwise_map.mp (eq.symm ▸ desc : (xs.map (Emit.label f)).Pairwise (fun a b => b.1 < a.1))
  have inj : (xs.map fun a => (Emit.label f a).1).Nodup :=
    List.pairwise_map.mpr (sorted.imp fun h => h.ne')
  obtain ⟨l,below⟩ := (ps.finite_toSet.image Prod.fst).bddBelow
  obtain ⟨r,above⟩ := (ps.finite_toSet.image Prod.fst).bddAbove
  have ran (z : Point) (m : z ∈ ps) : z.1 ∈ Icc l r :=
    ⟨below ⟨z,m,rfl⟩,above ⟨z,m,rfl⟩⟩
  refine ⟨f,prev,l,r,fun x m => ⟨(loc _ m).2,ran _ (trace x m)⟩,sorted.imp fun h => h.le,
    fun a m b n e => congrArg Emit.key (List.inj_on_of_nodup_map inj m n e),?_,?_,?_⟩
  · rw [eq]
    ext z
    change z ∈ ps.toFinset ↔ (z ∈ B.equalities ∧ z ∉ A.equalities) ∨ z ∈ prev
    rw [Finset.mem_filter]
    constructor
    · intro m
      by_cases before : z ∈ A.equalities
      · exact .inr ⟨m,before⟩
      exact .inl ⟨all z (List.mem_toFinset.mp m),before⟩
    rintro (m|m)
    · exact List.mem_toFinset.mpr (new m)
    exact m.1
  · intro z m
    exact all z (List.mem_toFinset.mp (Finset.mem_filter.mp m).1)
  have sub : prev ⊆ prior.toFinset := by
    intro z m
    obtain ⟨p,h⟩ := Finset.mem_filter.mp m
    exact List.mem_toFinset.mpr (old _ (List.mem_toFinset.mp p) h)
  exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans cap)

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
