module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ChordState
public import DCH.Unified.Merger.DisjointCoreCreate.CutFacts
import Mathlib.Tactic

/-! A physical insertion preserves the geometric and length requirements
of the cut lists on both sides. Each cut is charged to a distinct mark. -/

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
variable {x : Data} {b : Bool} {u : Cut} {τ : Params} {k : Shortcut} {J : Inputs}
  {pre tail : List Loc}

theorem State.length (a : State x root h) (b) : (x.cuts b).length ≤ (x.lane b).length := by
  have nd := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_cons.mp a.unique).2).1).2.1
  have clean := nd.sublist (Cut.addr_sub _)
  rw [List.map_append] at clean
  have simple : ((x.cuts b).map Cut.addr).Nodup := by
    cases b
    · exact (List.nodup_append.mp clean).1
    exact (List.nodup_append.mp clean).2.1
  have sub : (x.cuts b).map Cut.addr ⊆ (x.lane b).filterMap Loc.shortcut := by
    intro i mi
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mi
    obtain ⟨_,_,br,_⟩ := a.guards b q mq
    exact List.mem_filterMap.mpr br.nonempty
  simpa using (simple.length_le_of_subset sub).trans (List.length_filterMap_le ..)

theorem Output.chords (o : Output h g root d l r vs top c)
    (old : ∀ b, Chords x b) (lane : x.lane d = span pre l vs r tail) :
    ∀ b, Chords (augment d c vs x) b := by
  intro b u mu
  change u ∈ (if d = b then [c] else []) ++ (x.cuts b).map (paintCut c.addr vs) at mu
  change u.left.point ∈ ((x.lane b).map (paint c.addr vs)).map Loc.point ∧
    u.right.point ∈ ((x.lane b).map (paint c.addr vs)).map Loc.point
  rw [paint_points]
  rcases List.mem_append.mp mu with born | prev_
  · split at born
    next eq =>
      subst b
      have hu := List.mem_singleton.mp born
      subst u
      obtain ⟨_,_,blk⟩ := o.split
      rw [lane,blk.left,blk.right]
      simp [span]
    contradiction
  obtain ⟨k,mk,rfl⟩ := List.mem_map.mp prev_
  exact old b k mk

theorem family (x : Data) (vs : List Loc) (d b : Bool)
    (ev : c.symbolic.evalOption τ = some k) :
    (augment d c vs x).family τ b =
      if d = b then insert k (x.family τ b) else x.family τ b := by
  have same : ((x.cuts b).map (paintCut c.addr vs)).filterMap
      (fun q => q.symbolic.evalOption τ) =
      (x.cuts b).filterMap (fun q => q.symbolic.evalOption τ) := by
    rw [List.filterMap_map];rfl
  by_cases eq : d = b <;> simp [Data.family,augment,eq,same,ev]

theorem lane_map (x : Data) (vs : List Loc) (d b : Bool) :
    ((augment d c vs x).lane b).map (Loc.eval τ) = (x.lane b).map (Loc.eval τ) := by
  simp only [augment,List.map_map];rfl

theorem Realized.facts {m : MarkerGap (J.side (!d)).toFinset (J.side d).toFinset (x.family τ d)}
    (p : Realized c τ m k) (after_ : State (augment d c vs x) root g)
    (old : ∀ b, CutFacts x J τ b) (lanes : ∀ b, (x.lane b).map (Loc.eval τ) = J.side b) :
    ∀ b, CutFacts (augment d c vs x) J τ b := by
  intro b
  constructor
  · rw [←lanes,List.length_map]
    simpa [augment] using after_.length b
  · intro u mu
    change u ∈ (if d = b then [c] else []) ++ (x.cuts b).map (paintCut c.addr vs) at mu
    rcases List.mem_append.mp mu with born | prev_
    · split at born
      next eq =>
        have hu := List.mem_singleton.mp born
        subst u
        have ev := p.eval
        unfold SymShortcut.evalOption at ev
        split at ev
        next less => exact less
        contradiction
      contradiction
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp prev_
    exact (old b).valid q mq
  · rw [family _ _ _ _ p.eval]
    by_cases eq : d = b
    · subst b
      rw [ite_eq_left rfl]
      intro u m
      rcases Finset.mem_insert.mp m with rfl | n
      · exact ⟨p.effective,p.legal⟩
      exact (old _).active _ n
    rw [ite_eq_right eq]; exact (old _).active
  rw [family _ _ _ _ p.eval]
  split
  next eq => subst b;exact p.separated
  exact (old b).apart

end DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
