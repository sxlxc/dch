module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRetired
import Mathlib.Tactic

/-! A replacement realizes the guarded-cut specification in its original
slab, with the four-vertex bound and local legality after retirement. -/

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


structure Renewal (x : Data) (d : Bool) (cs : List Cut) (c : Cut) (vs : List Loc)
    (τ : Params) (gap : MarkerGap S T H) (w : Shortcut) : Prop where
  kept : (discard x d cs).family τ d = protectedCuts gap
  current : (result x d cs c vs).family τ d = insert w (protectedCuts gap)
  eval : c.symbolic.evalOption τ = some w
  guard : gap.guardedCut (protectedCuts gap) = some w
  effective : w.effective T
  legal : w.Local (upperClosure S) (upperClosure T)
  strict : StrictLocal w S T
  small : w.extent (upperClosure T) ⊆ gap.slab
  separated : (↑((result x d cs c vs).family τ d) : Set Shortcut).PairwiseDisjoint
    (fun u => u.extent (upperClosure T))
  spacing : passes gap ((result x d cs c vs).family τ d)

theorem Model.renew (m : Model x h root d l r vs gone cs k c g)
    (a : State x root h) (geo : Geometry x I)
    (lane : x.lane d = span pre l vs r tail) (west : l.shortcut = none) (east : r.shortcut = none)
    (nonempty : vs ≠ []) :
    ∀ᶠ τ in levels, ∀ gap : Opening x I d τ, matchesRun gap τ l r vs →
      ∃ w, Renewal x d cs c vs τ gap w := by
  filter_upwards [m.classify a geo lane west east,geo.facts] with τ same facts
  intro gap run
  have kept := same gap run
  obtain ⟨w,guard,lo,hi⟩ := run.guard nonempty
  obtain ⟨effective,legal,strict,small,sep,pass⟩ := new_chord guard (facts d).apart
  obtain ⟨_,_,blk⟩ := m.out.split
  have ev : c.symbolic.evalOption τ = some w := by
    apply SymShortcut.evalOption_eq_some
    · change w.left = c.left.point.eval τ
      rw [show c.left.point = l.point from (congrArg Loc.point blk.left).trans rfl];exact lo
    change w.right = c.right.point.eval τ
    rw [show c.right.point = r.point from (congrArg Loc.point blk.right).trans rfl];exact hi
  have current : (result x d cs c vs).family τ d = insert w (protectedCuts gap) := by
    rw [result,Chord.family _ _ _ _ ev,ite_eq_left rfl,kept]
  exact ⟨w,kept,current,ev,guard,effective,legal,strict,small,current.symm ▸ sep,current.symm ▸ pass⟩

theorem Renewal.facts {J : Inputs} {gap : MarkerGap (J.side (!d)).toFinset
      (J.side d).toFinset (x.family τ d)}
    (p : Renewal x d cs c vs τ gap w) (state : State (result x d cs c vs) root g)
    (old : ∀ b, CutFacts (discard x d cs) J τ b)
    (lanes : ∀ b, (x.lane b).map (Loc.eval τ) = J.side b) :
    ∀ b, CutFacts (result x d cs c vs) J τ b := by
  intro b
  constructor
  · rw [←lanes,List.length_map]
    simpa [result,augment,discard] using state.length b
  · intro u mu
    change u ∈ (if d = b then [c] else []) ++
      ((discard x d cs).cuts b).map (paintCut c.addr vs) at mu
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
  · rw [result,Chord.family _ _ _ _ p.eval]
    split
    next eq =>
      subst b
      intro u mu
      rcases Finset.mem_insert.mp mu with rfl|n
      · exact ⟨p.effective,p.legal⟩
      exact (old d).active _ n
    exact (old b).active
  by_cases eq : d = b
  · subst b;exact p.separated
  rw [result,Chord.family _ _ _ _ p.eval,ite_eq_right eq]
  exact (old b).apart

def ReadyRun (x : Data) (I : Params → Inputs) (d : Bool) (l r : Loc) (vs : List Loc) :=
  ∀ᶠ τ in levels, ∃ gap : Opening x I d τ, matchesRun gap τ l r vs

theorem Model.geometry (m : Model x h root d l r vs gone cs k c g)
    (a : State x root h) (geo : Geometry x I)
    (lane : x.lane d = span pre l vs r tail) (west : l.shortcut = none) (east : r.shortcut = none)
    (nonempty : vs ≠ []) (elig : ReadyRun x I d l r vs) :
    Geometry (result x d cs c vs) I := by
  have prev := m.surviving geo
  refine ⟨m.out.chords prev.chords lane,?_,?_⟩
  · filter_upwards [prev.lanes] with τ info
    exact ⟨info.1,fun b => (lane_map (discard x d cs) vs d b).trans (info.2 b)⟩
  filter_upwards [m.renew a geo lane west east nonempty,prev.facts,geo.lanes,elig]
    with τ renew facts info run
  obtain ⟨gap,entry⟩ := run
  obtain ⟨_,p⟩ := renew gap entry
  exact p.facts (m.state a lane nonempty) facts info.2

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
