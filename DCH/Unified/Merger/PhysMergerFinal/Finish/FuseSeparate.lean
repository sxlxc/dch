module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMissing
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseDeck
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



variable {J : Inputs}

theorem extent_slice (legal : J.Legal) (track : Tracked x J τ d)
    {gap : MarkerGap (J.side (!d)).toFinset (J.side d).toFinset (x.family τ d)}
    (run : gap.eligible (protectedCuts gap) = vs.map (Loc.eval τ)) (inc : vs ⊆ x.lane d)
    (mu : u ∈ x.cuts d) (ev : u.symbolic.evalOption τ = some w)
    (mv : v ∈ x.lane d) (mark : v.shortcut = some u.addr) :
    w.extent (upperClosure (J.side d).toFinset) ⊆ gap.slab ↔ v ∈ vs := by
  have old : w ∈ x.family τ d := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mu,ev⟩)
  have vert : v.eval τ ∈ upperVertices (J.side d).toFinset := by
    rw [←mem_upperChain,←legal.side_canonical,←track.source]
    exact List.mem_map_of_mem mv
  rw [exposed_iff (gap:=gap) old track.apart vert (track.covered _ mu _ ev _ mv mark),run]
  have nd : ((x.lane d).map (Loc.eval τ)).Nodup := by
    rw [track.source,legal.side_canonical]
    exact (upperChain_increasing _).imp (fun p => fun e => p.ne (congrArg Prod.fst e))
  constructor
  · intro m
    obtain ⟨y,my,same⟩ := List.mem_map.mp m
    exact (List.inj_on_of_nodup_map nd (inc my) mv same) ▸ my
  exact List.mem_map_of_mem

def Separate (vs pre : List Loc) :=
  ∀ v ∈ vs, ∀ i, v.shortcut = some i → ∀ w ∈ pre, w.shortcut ≠ some i

theorem separate (a : State x root h)
    (geo : ∀ᶠ τ in levels, (I τ).Legal ∧ Tracked x (I τ) τ d)
    (lane : x.lane d = pre ++ vs ++ tail)
    (eligible : ∀ᶠ τ in levels, ∃ gap : Opening x I d τ,
      gap.eligible (protectedCuts gap) = vs.map (Loc.eval τ)) :
    Separate vs pre ∧ Separate vs tail := by
  obtain ⟨τ,⟨legal,track⟩,gap,run⟩ := (geo.and eligible).exists
  have inc : vs ⊆ x.lane d := fun _ m => by simp [lane,m]
  have core (v) (mv : v ∈ vs) (i : ℕ) (mark : v.shortcut = some i)
      (w) (mw : w ∈ x.lane d) (hit : w.shortcut = some i) : w ∈ vs := by
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp (a.marks _ _ (inc mv) _ mark)
    let z : Shortcut := ⟨u.left.eval τ,u.right.eval τ,track.valid u mu⟩
    have ev : u.symbolic.evalOption τ = some z := SymShortcut.evalOption_eq_some rfl rfl
    exact (extent_slice legal track run inc mu ev mw hit).mp
      ((extent_slice legal track run inc mu ev (inc mv) mark).mpr mv)
  have nd := (a.lanes d).unique.of_map
  rw [lane] at nd
  have dis := List.nodup_append.mp nd
  constructor
  · intro v mv i m w mw hit
    exact (List.nodup_append.mp dis.1).2.2 _ mw _
      (core _ mv _ m w (by simp [lane,mw]) hit) rfl
  intro v mv i m w mw hit
  exact dis.2.2 _ (List.mem_append_right _
    (core _ mv _ m w (by simp [lane,mw]) hit)) _ mw rfl

theorem Frame.protected_family (fr : Frame x h root d vs gone cs g)
    (legal : J.Legal) (track : Tracked x J τ d)
    {gap : MarkerGap (J.side (!d)).toFinset (J.side d).toFinset (x.family τ d)}
    (inc : vs ⊆ x.lane d)
    (run : gap.eligible (protectedCuts gap) = vs.map (Loc.eval τ)) :
    (discard x d cs).family τ d = protectedCuts gap := by
  have nd : ((gone ++ cs).map Cut.addr).Nodup := by
    rw [(fr.order.map _).nodup_iff]
    exact (Cut.addr_sub _).nodup (List.nodup_cons.mp (distinct_list fr.state d)).2
  rw [List.map_append] at nd
  have test (u : Cut) (mu : u ∈ x.cuts d) (w : Shortcut) (ev : u.symbolic.evalOption τ = some w) :
      u ∈ cs ↔ ¬ w.extent (upperClosure (J.side d).toFinset) ⊆ gap.slab := by
    obtain ⟨_,_,br,_⟩ := fr.state.guards d u mu
    obtain ⟨v,mv,mark⟩ := br.nonempty
    rw [extent_slice legal track run inc mu ev mv mark]
    exact ⟨fun mc inside => (List.nodup_append.mp nd).2.2 _ (fr.covered v inside _ mark) _
      (List.mem_map_of_mem mc) rfl,fr.pending mu mv mark⟩
  ext w
  rw [protectedCuts,Finset.mem_filter]
  simp only [Data.family,own,List.mem_toFinset,List.mem_filterMap]
  constructor
  · rintro ⟨u,mu,ev⟩
    exact ⟨⟨u,fr.sub mu,ev⟩,(test _ (fr.sub mu) w ev).mp mu⟩
  rintro ⟨⟨u,mu,ev⟩,off⟩
  exact ⟨_,(test _ mu w ev).mpr off,ev⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
