module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseBefore
import Mathlib.Tactic

/-! Both old and new pointers remain correct even when the allocator reuses
a freshly deleted cut address. -/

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

theorem retag (br : Bracket xs u a z) (ne : i ≠ u.addr)
    (clear : ∀ v ∈ xs, v.addr ∈ vs.map Loc.addr → v.shortcut ≠ some u.addr) :
    Bracket (xs.map (paint i vs)) (paintCut i vs u) (paint i vs a) (paint i vs z) := by
  have same (v) (m : v ∈ xs) : (paint i vs v).shortcut = some (paintCut i vs u).addr ↔
      v.shortcut = some u.addr := by
    change (if v.addr ∈ vs.map Loc.addr then some i else v.shortcut) = some u.addr ↔ _
    split
    next yes => exact iff_of_false (mt Option.some.inj ne) (clear _ m yes)
    rfl
  refine ⟨List.mem_map_of_mem br.left,List.mem_map_of_mem br.right,
    mt (same _ br.left).mp br.neLeft,mt (same _ br.right).mp br.neRight,
    ?_,?_,?_,?_⟩
  · rw [paint_points];exact br.leftTip
  · rw [paint_points];exact br.rightTip
  · obtain ⟨v,m,p⟩ := br.nonempty
    exact ⟨_,List.mem_map_of_mem m,(same _ m).mpr p⟩
  filter_upwards [br.run] with τ run
  refine ⟨List.pairwise_map.mpr run.1,?_⟩
  intro v mv
  obtain ⟨w,m,rfl⟩ := List.mem_map.mp mv
  exact (same _ m).trans (run.2 _ m)

theorem Model.born (m : Model x h root d l r vs gone cs k c g) (a : State x root h)
    (lane : x.lane d = span pre l vs r tail) (nonempty : vs ≠ []) :
    Bracket (span pre l (vs.map (recolor c.addr)) r tail) c l r := by
  let clean (v : Loc) := {v with shortcut := none}
  have ord : ordered (span pre l (vs.map clean) r tail) := by
    have equal : (span pre l (vs.map clean) r tail).map Loc.point =
        (x.lane d).map Loc.point := by simp [lane,span,List.map_map,clean,Function.comp_def]
    filter_upwards [a.order d] with τ ord
    have sorted : ((x.lane d).map Loc.point).Pairwise
        (fun x y => (x.eval τ).1 < (y.eval τ).1) := List.pairwise_map.mpr ord
    rw [←equal] at sorted
    have final := List.pairwise_map.mp sorted
    exact final
  have old (v) (mv : v ∈ (pre++[l]) ++ (r::tail)) : v.shortcut ≠ some c.addr := by
    have in_lane : v ∈ x.lane d := by simp [span,lane] at mv ⊢;tauto
    have outside : v ∉ vs := by
      have nd := (a.lanes d).unique.of_map
      rw [lane,span,List.nodup_append,List.nodup_append] at nd
      intro inside
      rcases List.mem_append.mp mv with e | e
      · exact nd.1.2.2 _ e _ inside rfl
      exact nd.2.2 _ (List.mem_append_right _ inside) _ e rfl
    intro eq
    obtain ⟨u,mu,addr⟩ := List.mem_map.mp (m.mark a in_lane outside eq)
    apply m.out.fresh
    rw [←addr]
    exact (m.inventory a).2.1 _ (cut_id (List.mem_flatMap.mpr ⟨_,mem_pool mu,List.mem_cons_self⟩))
  have off (v) (mv : v ∈ span pre l (vs.map clean) r tail) : v.shortcut ≠ some c.addr := by
    rcases List.mem_append.mp mv with e | e
    · rcases List.mem_append.mp e with m | m
      · exact old _ (List.mem_append_left _ m)
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      intro eq
      contradiction
    exact old _ (List.mem_append_right _ e)
  obtain ⟨_,_,block⟩ := m.out.split
  have br := block.bracket ord off (by simpa)
  rw [List.map_map] at br
  exact br

theorem Model.written (m : Model x h root d l r vs gone cs k c g) :
    Output k g root d l r vs (Chord.first (discard x d cs) d) c := by
  rw [Chord.first,own]
  exact m.out

theorem Model.all_guards (m : Model x h root d l r vs gone cs k c g)
    (a : State x root h) (lane : x.lane d = span pre l vs r tail) (nonempty : vs ≠ []) :
    SpineFront.GuardRows (result x d cs c vs) g := by
  intro b u mu
  have inc : vs ⊆ x.lane d := by intro v n;simp [lane,span,n]
  have sub : vs ⊆ (discard x d cs).all := fun _ n => mem_all (inc n)
  change u ∈ (if d = b then [c] else []) ++
    ((discard x d cs).cuts b).map (paintCut c.addr vs) at mu
  rcases List.mem_append.mp mu with new | old
  · split at new
    next eq =>
      subst b
      have hu := List.mem_singleton.mp new
      subst u
      refine ⟨_,_,?_,m.out.pinned⟩
      change Bracket ((x.lane d).map _) _ _ _
      have nd := (a.lanes d).unique
      rw [lane] at nd ⊢
      rw [paint_span nd]
      exact m.born a lane nonempty
    contradiction
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp old
  obtain ⟨_,_,br,pin⟩ := m.guards a b _ mw
  have diff : c.addr ≠ w.addr := by
    obtain ⟨_,rd,_⟩ := pin.2
    exact fun eq => m.out.fresh (eq.symm ▸ Finmap.mem_of_lookup_eq_some rd)
  have nd := (m.inventory a).1
  exact ⟨_,_,retag br diff (fun _ mv hit =>
    m.survivor a mw (a.mem_marked (b:=b) mv inc hit).1),m.written.preserve pin
      (first_copy nd mw (by simp) sub) (first_copy nd mw (by simp) sub)⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
