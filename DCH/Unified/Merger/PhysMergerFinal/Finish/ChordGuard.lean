module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ChordArchive
import Mathlib.Tactic

/-! The new mark interval preserves all existing tip brackets, including
the case where an old live pin is itself at a vertex of a different cut. -/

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

variable {x : Data} {b : Bool} {u : Cut} {a z : Loc} {xs pre tail : List Loc}

theorem paint_bracket (old : Bracket xs u a z)
    (diff : i ≠ u.addr) (vacant : ∀ v ∈ xs, v.addr ∈ vs.map Loc.addr → v.shortcut = none) :
    Bracket (xs.map (paint i vs)) (paintCut i vs u) (paint i vs a) (paint i vs z) := by
  have eq (v) (m : v ∈ xs) : (paint i vs v).shortcut = some (paintCut i vs u).addr ↔
      v.shortcut = some u.addr := by
    change (if v.addr ∈ vs.map Loc.addr then some i else v.shortcut) = some u.addr ↔ _
    split
    next yes => simp [diff,vacant v m yes]
    rfl
  refine ⟨List.mem_map_of_mem old.left,List.mem_map_of_mem old.right,
    fun e => old.neLeft ((eq _ old.left).mp e),fun e => old.neRight ((eq _ old.right).mp e),
    ?_,?_,?_,?_⟩
  · rw [paint_points];exact old.leftTip
  · rw [paint_points];exact old.rightTip
  · obtain ⟨v,m,p⟩ := old.nonempty
    exact ⟨_,List.mem_map_of_mem m,(eq _ m).mpr p⟩
  filter_upwards [old.run] with τ run
  refine ⟨List.pairwise_map.mpr run.1,?_⟩
  intro v mv
  obtain ⟨w,m,rfl⟩ := List.mem_map.mp mv
  exact (eq _ m).trans (run.2 _ m)

def Unchanged (root : ℕ) (top : Option ℕ) (vs : List Loc) (i : ℕ) :=
  root ≠ i ∧ top ≠ some i ∧ i ∉ vs.map Loc.addr

theorem Output.unchanged (o : Output h g root d l r vs top c)
    (m : Unchanged root top vs i) {row : Row} (rd : h.lookup i = some row) :
    g.lookup i = some row := o.keep rd m.1 m.2.1 m.2.2

theorem Output.preserve (o : Output h g root d l r vs top c)
    (pins : SpineFront.PinnedRow h u a z)
    (one : Unchanged root top vs u.left.cache) (two : Unchanged root top vs u.right.cache) :
    SpineFront.PinnedRow g (paintCut c.addr vs u) (paint c.addr vs a) (paint c.addr vs z) := by
  obtain ⟨⟨pl,pr⟩,_,lk,k0,k1,k8,k9⟩ := pins
  obtain ⟨_,rd,fields⟩ := o.old lk
  refine ⟨⟨o.unchanged one pl,o.unchanged two pr⟩,_,rd,?_,?_,?_,?_⟩
  · rw [fields,ite_eq_right (by cases d <;> simp +decide)];exact k0
  · rw [fields,ite_eq_right (by cases d <;> simp +decide)];exact k1
  · rw [fields,ite_eq_right (by cases d <;> simp +decide)];exact k8
  rw [fields,ite_eq_right (by cases d <;> simp +decide)];exact k9

theorem Output.guards (o : Output h g root d l r vs top c)
    (pins : SpineFront.GuardRows x h)
    (off : ∀ b, ∀ u ∈ x.cuts b,
      Unchanged root top vs u.left.cache ∧ Unchanged root top vs u.right.cache)
    (vacant : ∀ b, ∀ v ∈ x.lane b, v.addr ∈ vs.map Loc.addr → v.shortcut = none)
    (span_ : x.lane d = span pre l vs r tail) (nd : ((x.lane d).map Loc.addr).Nodup)
    (born : Bracket (span pre l (vs.map (recolor c.addr)) r tail) c l r) :
    SpineFront.GuardRows (augment d c vs x) g := by
  intro b u m
  change u ∈ (if d = b then [c] else []) ++ (x.cuts b).map (paintCut c.addr vs) at m
  rcases List.mem_append.mp m with new | old
  · split at new
    next eq =>
      subst b
      have hu := List.mem_singleton.mp new
      subst u
      refine ⟨_,_,?_,o.pinned⟩
      change Bracket ((x.lane d).map _) _ _ _
      rw [span_] at nd ⊢
      rwa [paint_span nd]
    contradiction
  obtain ⟨k,mk,rfl⟩ := List.mem_map.mp old
  obtain ⟨_,_,br,p⟩ := pins b _ mk
  obtain ⟨one,two⟩ := off b _ mk
  have diff : c.addr ≠ k.addr := by
    obtain ⟨_,rd,_⟩ := p.2
    exact fun eq => o.fresh (eq.symm ▸ Finmap.mem_of_lookup_eq_some rd)
  exact ⟨_,_,paint_bracket br diff (vacant b),o.preserve p one two⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
