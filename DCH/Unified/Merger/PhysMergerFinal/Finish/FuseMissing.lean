module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSources
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



private theorem missing_ends (a : State x root h)
    (geo : ∀ᶠ τ in levels, (I τ).Legal ∧ Tracked x (I τ) τ d)
    (mc : c ∈ x.cuts d)
    (eligible : ∀ᶠ τ in levels, ∃ gap : Opening x I d τ,
      v.eval τ ∈ gap.eligible (protectedCuts gap) ∧
      ∀ y ∈ gap.eligible (protectedCuts gap),
        if b then y.1 ≤ (v.eval τ).1 else (v.eval τ).1 ≤ y.1)
    (mv : v ∈ x.lane d) (mark : v.shortcut = some c.addr) :
    (if b then c.right.point else c.left.point) ∉ (x.lane d).map Loc.point := by
  intro exists_
  obtain ⟨l,r,br,_⟩ := a.guards d _ mc
  obtain ⟨τ,⟨_,order⟩,⟨legal,track⟩,gap,hit,bound⟩ := (br.run.and (geo.and eligible)).exists
  let k : Shortcut := ⟨c.left.eval τ,c.right.eval τ,track.valid c mc⟩
  have ev : c.symbolic.evalOption τ = some k := SymShortcut.evalOption_eq_some rfl rfl
  have old : k ∈ x.family τ d := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mc,ev⟩)
  have vert (z) (m : z ∈ x.lane d) : z.eval τ ∈ upperVertices ((I τ).side d).toFinset := by
    rw [←mem_upperChain,←legal.side_canonical,←track.source]
    exact List.mem_map_of_mem m
  have small : k.extent (upperClosure ((I τ).side d).toFinset) ⊆ gap.slab :=
    (exposed_iff old track.apart (vert _ mv) (track.covered _ mc k ev _ mv mark)).mpr hit
  have between := (order v mv).mp mark
  cases b
  · have same : l.eval τ = k.left := congrArg (TaggedPoint.eval τ) (br.leftTip exists_)
    have inside : (l.eval τ).1 ∈ k.extent (upperClosure ((I τ).side d).toFinset) := by
      simp only [Shortcut.extent,Set.mem_ofPred_eq]
      rw [same]
      simpa [Shortcut.height] using (same ▸ (vert _ br.left).1 :
        k.left ∈ upperClosure ((I τ).side d).toFinset)
    exact between.1.not_ge (bound _ (revealed old track.apart small (vert _ br.left) inside))
  have same : r.eval τ = k.right := congrArg (TaggedPoint.eval τ) (br.rightTip exists_)
  have inside : (r.eval τ).1 ∈ k.extent (upperClosure ((I τ).side d).toFinset) := by
    have right : k.height k.right.1 = k.right.2 := by
      rw [Shortcut.height,edgeSlope,div_mul_cancel₀ _ (sub_ne_zero.mpr k.ordered.ne')]
      ring
    simp only [Shortcut.extent,Set.mem_ofPred_eq]
    rw [same,right]
    exact same ▸ (vert _ br.right).1
  exact between.2.not_ge (bound _ (revealed old track.apart small (vert _ br.right) inside))

theorem missing_left (a : State x root h)
    (geo : ∀ᶠ τ in levels, (I τ).Legal ∧ Tracked x (I τ) τ d)
    (mc : c ∈ x.cuts d)
    (eligible : ∀ᶠ τ in levels, ∃ gap : Opening x I d τ,
      gap.eligible (protectedCuts gap) = l.eval τ :: vs.map (Loc.eval τ))
    (ml : l ∈ x.lane d) (mark : l.shortcut = some c.addr) :
    c.left.point ∉ (x.lane d).map Loc.point := by
  refine missing_ends (b:=false) a geo mc ?_ ml mark
  filter_upwards [eligible] with τ ready
  obtain ⟨gap,eq⟩ := ready
  have sorted : (gap.eligible (protectedCuts gap)).Pairwise (fun p q => p.1 < q.1) :=
    ((upperChain_increasing _).filter _).filter _
  refine ⟨gap,by simp [eq],?_⟩
  rw [eq] at sorted ⊢
  intro y my
  rcases List.mem_cons.mp my with rfl|m
  · exact le_rfl
  exact ((List.pairwise_cons.mp sorted).1 _ m).le

theorem missing_right (a : State x root h)
    (geo : ∀ᶠ τ in levels, (I τ).Legal ∧ Tracked x (I τ) τ d)
    (mc : c ∈ x.cuts d)
    (eligible : ∀ᶠ τ in levels, ∃ gap : Opening x I d τ,
      gap.eligible (protectedCuts gap) = vs.map (Loc.eval τ) ++ [r.eval τ])
    (mr : r ∈ x.lane d) (mark : r.shortcut = some c.addr) :
    c.right.point ∉ (x.lane d).map Loc.point := by
  refine missing_ends (b:=true) a geo mc ?_ mr mark
  filter_upwards [eligible] with τ ready
  obtain ⟨gap,eq⟩ := ready
  have sorted : (gap.eligible (protectedCuts gap)).Pairwise (fun p q => p.1 < q.1) :=
    ((upperChain_increasing _).filter _).filter _
  refine ⟨gap,by simp [eq],?_⟩
  rw [eq] at sorted ⊢
  intro y my
  rcases List.mem_append.mp my with m|m
  · exact ((List.pairwise_append.mp sorted).2.2 _ m _ List.mem_cons_self).le
  rw [List.mem_singleton.mp m]
  exact le_rfl

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
