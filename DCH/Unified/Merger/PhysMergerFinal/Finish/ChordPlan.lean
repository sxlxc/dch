module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ChordFacts
import Mathlib.Tactic

/-! The eligibility test itself implies that the physical marking loop
cannot overwrite any existing shortcut mark. The output has the same
hypotheses needed for the next gap, including the base lane orders. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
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

open DisjointCoreWindow
variable {x : Data} {b : Bool} {u : Cut} {τ : Params} {k : Shortcut}
  {I : Params → Inputs} {pre tail : List Loc}

structure Geometry (x : Data) (I : Params → Inputs) : Prop where
  chords : ∀ b, Chords x b
  lanes : ∀ᶠ τ in levels, (I τ).Legal ∧
    ∀ b, (x.lane b).map (Loc.eval τ) = (I τ).side b
  facts : ∀ᶠ τ in levels, ∀ b, CutFacts x (I τ) τ b

abbrev Opening (x : Data) (I : Params → Inputs) (d : Bool) (τ : Params) :=
  MarkerGap ((I τ).side (!d)).toFinset ((I τ).side d).toFinset (x.family τ d)

def Eligible (x : Data) (I : Params → Inputs) (d : Bool) (l r : Loc) (vs : List Loc) :=
  ∀ᶠ τ in levels, ∃ m : Opening x I d τ, Exterior m ∧
    m.eligible (x.family τ d) = l.eval τ :: vs.map (Loc.eval τ) ++ [r.eval τ]

theorem Eligible.vacant (a : Eligible x I d l r vs)
    (geo : Geometry x I) (state : State x root h) (inc : vs ⊆ x.lane d) :
    ∀ v ∈ vs, v.shortcut = none := by
  intro v mv
  cases mark : v.shortcut with
  | none => rfl
  | some i =>
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp (state.marks d _ (inc mv) _ mark)
    obtain ⟨p,q,br,_⟩ := state.guards d _ mu
    obtain ⟨τ,⟨_,run⟩,⟨legal,lanes⟩,facts,m,_,points⟩ :=
      (br.run.and (geo.lanes.and (geo.facts.and a))).exists
    have pEq : p.point = u.left.point := br.leftTip (geo.chords d u mu).1
    have qEq : q.point = u.right.point := br.rightTip (geo.chords d u mu).2
    have mid := (run _ (inc mv)).mp mark
    let k : Shortcut := ⟨p.eval τ,q.eval τ,mid.1.trans mid.2⟩
    have ev : u.symbolic.evalOption τ = some k := SymShortcut.evalOption_eq_some
      (congrArg (TaggedPoint.eval τ) pEq) (congrArg (TaggedPoint.eval τ) qEq)
    have vert (z) (n : z ∈ x.lane d) : z.eval τ ∈ upperVertices ((I τ).side d).toFinset := by
      rw [←mem_upperChain,←legal.side_canonical,←lanes]
      exact List.mem_map_of_mem n
    have eligible : v.eval τ ∈ m.eligible (x.family τ d) := by
      rw [points]
      exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mv))
    have outside := of_decide_eq_true (List.mem_filter.mp eligible).2
    exfalso
    apply outside k (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mu,ev⟩))
    rw [k.extent_of_vertices (vert p br.left) (vert q br.right)]
    exact ⟨mid.1.le,mid.2.le⟩

def Built (x : Data) (I : Params → Inputs) (d : Bool) (c : Cut) :=
  ∀ᶠ τ in levels, ∃ (m : Opening x I d τ) (k : Shortcut), Realized c τ m k

theorem Output.built (o : Output h g root d l r vs top c)
    (geo : Geometry x I) (a : Eligible x I d l r vs) (nonempty : vs ≠ []) :
    Built x I d c := by
  filter_upwards [geo.facts,a] with τ facts e
  obtain ⟨m,away,points⟩ := e
  exact ⟨m,o.realized nonempty ⟨away,points,(facts d).apart⟩⟩

theorem Built.geometry (u : Built x I d c)
    (o : Output h g root d l r vs top c) (geo : Geometry x I)
    (lane : x.lane d = span pre l vs r tail) (after_ : State (augment d c vs x) root g) :
    Geometry (augment d c vs x) I := by
  refine ⟨o.chords geo.chords lane,?_,?_⟩
  · filter_upwards [geo.lanes] with τ info
    exact ⟨info.1,fun b => (lane_map x vs d b).trans (info.2 b)⟩
  filter_upwards [geo.lanes,geo.facts,u] with τ info facts born
  obtain ⟨_,_,p⟩ := born
  exact p.facts after_ facts info.2

theorem close_runs (a : State x root s.heap) (geo : Geometry x I)
    (lane : x.lane d = span pre l vs r tail) (nonempty : vs ≠ [])
    (elig : Eligible x I d l r vs)
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (tag : s.reg 2 = .ptr root) :
    ∃ t c, (install d).Runs s t (5*vs.length+58) (s.size+3) ∧
      Output s.heap t.heap root d l r vs (first x d) c ∧
      State (augment d c vs x) root t.heap ∧ Geometry (augment d c vs x) I ∧
      Built x I d c ∧ (∀ b, Resident x s.heap b → Resident (augment d c vs x) t.heap b) ∧
      t.reg 9 = .ptr c.addr ∧ t.reg 0 = .ptr r.addr ∧ t.reg 1 = .ptr r.addr ∧ t.reg 2 = .ptr root := by
  have vacant := elig.vacant geo a (by intro v m;simp [lane,span,m])
  obtain ⟨_,_,run,out,state,res,head,left,right,hdr⟩ :=
    insert_runs a lane nonempty vacant lo hi tag
  have built := out.built geo elig nonempty
  exact ⟨_,_,run,out,state,built.geometry out geo lane state,built,res,head,left,right,hdr⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
