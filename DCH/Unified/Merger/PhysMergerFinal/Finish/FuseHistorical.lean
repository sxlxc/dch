module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRetired
import Mathlib.Tactic

/-! Membership in a replacement run is determined by the actual shortcut extents. The defining points may have left the hull. -/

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


/-- Every marked point belongs to the extent of the line it names. -/
structure Tracked (x : Data) (J : Inputs) (τ : Params) (d : Bool) extends CutFacts x J τ d where
  source : (x.lane d).map (Loc.eval τ) = J.side d
  covered : ∀ u ∈ x.cuts d, ∀ w, u.symbolic.evalOption τ = some w →
    ∀ v ∈ x.lane d, v.shortcut = some u.addr → (v.eval τ).1 ∈ w.extent (upperClosure (J.side d).toFinset)
  strict : ∀ w ∈ x.family τ d, StrictLocal w (J.side (!d)).toFinset (J.side d).toFinset

theorem Tracked.of_direction {J : Inputs} (geo : DisjointCore.Direction τ J x d)
    (a : State x root h) : Tracked x J τ d := by
  have len := a.length d
  rw [←List.length_map (f:=Loc.eval τ),geo.source] at len
  refine ⟨⟨len,geo.valid,geo.active,geo.apart⟩,geo.source,?_,geo.strictLocal⟩
  intro u mu w ev v mv mark
  obtain ⟨_,eq,above⟩ := (geo.owners _ mv _ mu).mp mark
  cases Option.some.inj (eq.symm.trans ev)
  have inside : v.eval τ ∈ upperClosure (J.side d).toFinset := by
    apply subset_upperClosure
    rw [Finset.mem_coe,List.mem_toFinset,←geo.source]
    exact List.mem_map_of_mem mv
  obtain ⟨y,le,mem⟩ := inside
  exact ⟨y,above.le.trans le,mem⟩

/-- Every covered point is visible after discarding all
cuts contained in the gap exactly when its own cut is discarded. -/
theorem exposed_iff (mw : w ∈ H)
    (apart : (↑H : Set Shortcut).PairwiseDisjoint (fun u => u.extent (upperClosure T)))
    {p : Point} (vert : p ∈ upperVertices T) (cover : p.1 ∈ w.extent (upperClosure T)) :
    w.extent (upperClosure T) ⊆ gap.slab ↔ p ∈ gap.eligible (protectedCuts gap) := by
  refine ⟨fun small => revealed mw apart small vert cover,?_⟩
  intro seen
  by_contra out
  exact of_decide_eq_true (List.mem_filter.mp seen).2 w (Finset.mem_filter.mpr ⟨mw,out⟩) cover

/-- Include both end vertices. A historical cut can have its first
marked point at either end of the new run. -/
theorem extent_run {J : Inputs} (legal : J.Legal)
    (geo : Tracked x J τ d)
    {gap : MarkerGap (J.side (!d)).toFinset (J.side d).toFinset (x.family τ d)}
    (run : matchesRun gap τ l r vs) (lane : x.lane d = span pre l vs r tail)
    (mu : u ∈ x.cuts d) (ev : u.symbolic.evalOption τ = some w)
    (mv : v ∈ x.lane d) (mark : v.shortcut = some u.addr) :
    w.extent (upperClosure (J.side d).toFinset) ⊆ gap.slab ↔ v ∈ l::vs ++ [r] := by
  have cover := geo.covered u mu w ev v mv mark
  have old : w ∈ x.family τ d := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mu,ev⟩)
  have vert : v.eval τ ∈ upperVertices (J.side d).toFinset := by
    rw [←mem_upperChain,←legal.side_canonical,←geo.source]
    exact List.mem_map_of_mem mv
  rw [exposed_iff (gap:=gap) old geo.apart vert cover,run]
  have nd : ((x.lane d).map (Loc.eval τ)).Nodup := by
    rw [geo.source, legal.side_canonical]
    exact (upperChain_increasing _).imp (fun p => fun e => p.ne (congrArg Prod.fst e))
  have sub : (l :: vs ++ [r]) ⊆ x.lane d := by
    intro a ha;simp [lane,span] at ha ⊢;tauto
  constructor
  · intro m
    obtain ⟨y,my,same⟩ := List.mem_map.mp (show v.eval τ ∈ (l :: vs ++ [r]).map (Loc.eval τ)
      by simpa only [List.map_append,List.map_cons,List.map_nil] using m)
    exact (List.inj_on_of_nodup_map nd (sub my) mv same) ▸ my
  intro m
  simpa only [List.map_append,List.map_cons,List.map_nil] using List.mem_map_of_mem (f:=Loc.eval τ) m

theorem Model.classify_historical (m : Model x h root d l r vs gone cs k c g)
    (a : State x root h) (geo : ∀ᶠ τ in levels, (I τ).Legal ∧ Tracked x (I τ) τ d)
    (lane : x.lane d = span pre l vs r tail) (west : l.shortcut = none) (east : r.shortcut = none) :
    ∀ᶠ τ in levels, ∀ gap : Opening x I d τ, matchesRun gap τ l r vs →
      (discard x d cs).family τ d = protectedCuts gap := by
  filter_upwards [geo] with τ info
  intro gap run
  have classify (u : Cut) (mu : u ∈ x.cuts d) (w : Shortcut) (ev : u.symbolic.evalOption τ = some w) :
      w ∈ x.family τ d ∧
      ((w.extent (upperClosure ((I τ).side d).toFinset) ⊆ gap.slab) ↔ u ∈ gone) ∧
      (u ∈ cs → u ∉ gone) := by
    obtain ⟨_,_,br,_⟩ := a.guards d u mu
    obtain ⟨v,mv,mark⟩ := br.nonempty
    have old : w ∈ x.family τ d := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mu,ev⟩)
    have iff_ := extent_run info.1 info.2 run lane mu ev mv mark
    have nl : v ≠ l := by rintro rfl;cases west.symm.trans mark
    have nr : v ≠ r := by rintro rfl;cases east.symm.trans mark
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,nl,nr,false_or,or_false] at iff_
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

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
