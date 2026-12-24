module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseExtent
import Mathlib.Tactic

/-! The linked-list traversal retires exactly the obsolete cuts. -/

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


theorem Model.classify (m : Model x h root d l r vs gone cs k c g)
    (a : State x root h) (geo : Geometry x I)
    (lane : x.lane d = span pre l vs r tail) (west : l.shortcut = none) (east : r.shortcut = none) :
    ∀ᶠ τ in levels, ∀ gap : Opening x I d τ, matchesRun gap τ l r vs →
      (discard x d cs).family τ d = protectedCuts gap := by
  filter_upwards [marked_at a geo d,geo.lanes,geo.facts,a.order d] with τ marked info facts ord
  intro gap run
  have classify (u : Cut) (mu : u ∈ x.cuts d) (w : Shortcut) (ev : u.symbolic.evalOption τ = some w) :
      w ∈ x.family τ d ∧
      ((w.extent (upperClosure ((I τ).side d).toFinset) ⊆ gap.slab) ↔ u ∈ gone) ∧
      (u ∈ cs → u ∉ gone) := by
    obtain ⟨_,_,br,_⟩ := a.guards d u mu
    obtain ⟨v,mv,mark⟩ := br.nonempty
    obtain ⟨ext,hit⟩ := marked u mu _ ev
    have old : w ∈ x.family τ d := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mu,ev⟩)
    have vert : v.eval τ ∈ upperVertices ((I τ).side d).toFinset := by
      rw [←mem_upperChain,←info.1.side_canonical,←info.2];exact List.mem_map_of_mem mv
    have iff_ := extent_iff run lane ord west east hit old ext (facts d).apart mv mark vert
    have skip (mc : u ∈ cs) (inside : v ∈ vs) : False :=
      m.survivor a (b:=d) (u:=u) (by rwa [own]) inside mark
    have seen := fun (n : u ∈ gone) => m.seen _ n _ mv mark
    refine ⟨old,iff_.trans ⟨?_,seen⟩,fun mc n => skip mc (seen n)⟩
    intro inside
    exact (List.mem_append.mp (m.removed.order.symm.subset mu)).resolve_right (fun mc => skip mc inside)
  ext w
  constructor
  · intro mw
    obtain ⟨u,mu,ev⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp mw)
    have yes := classify u (m.previous mu) w ev
    rw [own] at mu
    exact Finset.mem_filter.mpr ⟨yes.1,fun n => yes.2.2 mu (yes.2.1.mp n)⟩
  intro mw
  obtain ⟨old,off⟩ := Finset.mem_filter.mp mw
  obtain ⟨u,mu,ev⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp old)
  have no : u ∉ gone := fun n => off ((classify u mu w ev).2.1.mpr n)
  have yes := (List.mem_append.mp (m.removed.order.symm.subset mu)).resolve_left no
  exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨u,by rwa [own],ev⟩)

theorem Model.subfamily (m : Model x h root d l r vs gone cs k c g) (b : Bool) (τ : Params) :
    (discard x d cs).family τ b ⊆ x.family τ b := by
  intro w mw
  obtain ⟨u,mu,ev⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp mw)
  exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,m.previous mu,ev⟩)

theorem Model.surviving (m : Model x h root d l r vs gone cs k c g) (geo : Geometry x I) :
    Geometry (discard x d cs) I := by
  refine ⟨fun b u mu => geo.chords b u (m.previous mu),geo.lanes,?_⟩
  filter_upwards [geo.facts] with τ facts
  intro b
  have len : ((discard x d cs).cuts b).length ≤ (x.cuts b).length := by
    by_cases e : d = b
    · subst b
      rw [own,←m.removed.order.length_eq,List.length_append]
      omega
    rw [other e]
  refine ⟨len.trans (facts b).length,fun _ n => (facts b).valid _ (m.previous n),
    fun _ mw => (facts b).active _ (m.subfamily b τ mw),?_⟩
  intro u mu v mv ne
  exact (facts b).apart (m.subfamily b τ mu) (m.subfamily b τ mv) ne

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
