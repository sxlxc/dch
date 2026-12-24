module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ChordLane
import Mathlib.Tactic

/-! Reflect the physical marking pass on the two lists of locators.
The same map can be applied to references in site and owner descriptions. -/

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

open SpineFront (FullLanes)
variable {pre tail xs : List Loc} {b : Bool} {u : Cut}

def paint (i : ℕ) (vs : List Loc) (v : Loc) : Loc :=
  {v with shortcut := if v.addr ∈ vs.map Loc.addr then some i else v.shortcut}

def paintCut (i : ℕ) (vs : List Loc) (u : Cut) : Cut :=
  {u with left := paint i vs u.left, right := paint i vs u.right}

@[simp] theorem paint_addresses :
    (xs.map (paint i vs)).map Loc.addr = xs.map Loc.addr := by
  rw [List.map_map]; rfl

@[simp] theorem paint_points :
    (xs.map (paint i vs)).map Loc.point = xs.map Loc.point := by
  rw [List.map_map]; rfl

theorem paint_outside (sep : (xs.map Loc.addr).Disjoint (vs.map Loc.addr)) :
    xs.map (paint i vs) = xs := by
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro v mv
  have off := sep (List.mem_map_of_mem mv)
  rw [paint,ite_eq_right off];rfl

theorem paint_span (nd : ((span pre l vs r tail).map Loc.addr).Nodup) :
    (span pre l vs r tail).map (paint i vs) = span pre l (vs.map (recolor i)) r tail := by
  rw [span,List.map_append,List.map_append] at nd
  obtain ⟨nd',_,sep⟩ := List.nodup_append.mp nd
  have post : ((r::tail).map Loc.addr).Disjoint (vs.map Loc.addr) :=
    fun {_} a b => sep _ (List.mem_append_right _ b) _ a rfl
  have bef : ((pre++[l]).map Loc.addr).Disjoint (vs.map Loc.addr) :=
    fun {_} a b => (List.nodup_append.mp nd').2.2 _ a _ b rfl
  have same : vs.map (paint i vs) = vs.map (recolor i) := by
    apply List.map_congr_left
    intro v m
    simp [paint,recolor,List.mem_map_of_mem m]
  rw [span,List.map_append,List.map_append,paint_outside bef,
    paint_outside post,same];rfl

def Separate (root : ℕ) (top : Option ℕ) (xs : List Loc) :=
  ∀ v ∈ xs, root ≠ v.addr ∧ top ≠ some v.addr ∧ root ≠ v.cache

theorem Output.lanes (x : Output h g root d l r vs top c)
    (old : FullLanes h b xs) (off : Separate root top xs) :
    FullLanes g b (xs.map (paint c.addr vs)) := by
  refine ⟨by rw [paint_addresses]; exact old.unique,?_⟩
  intro i hi
  have m : i < xs.length := by simpa using hi
  obtain ⟨nr,nt,nc⟩ := off xs[i] (List.getElem_mem ..)
  obtain ⟨side,virt,⟨_,rd,base,succ,cache,before_,tag,node,cut⟩,_,lk,same,back⟩ :=
    old.cells i m
  obtain ⟨_,a,fields⟩ := x.old rd
  obtain ⟨_,p,bytes⟩ := x.old lk
  dsimp only
  rw [List.getElem_map,paint_addresses]
  refine ⟨side,virt,⟨_,a,?_,?_,?_,?_,?_,?_,?_⟩,_,p,?_,?_⟩
  · rw [fields,ite_eq_right (by simp +decide [nr])];exact base
  · rw [fields,ite_eq_right (by simp +decide [nr])];exact succ
  · rw [fields,ite_eq_right (by simp +decide [nr])];exact cache
  · rw [fields,ite_eq_right (by simp +decide [nr])];exact before_
  · rw [fields,ite_eq_right (by simp +decide [nr])];exact tag
  · rw [fields,ite_eq_right (by simp +decide [nr])];exact node
  · rw [fields]
    by_cases e : xs[i].addr ∈ vs.map Loc.addr <;> simp [e,nr,nt,cut,paint,optPtr]
  · intro j lt
    have ne : j ≠ 7 := by omega
    rw [bytes,ite_eq_right (by simp [ne,nc])]
    exact same j lt
  rw [bytes,ite_eq_right (by simp +decide [nc])]
  exact back

end DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
