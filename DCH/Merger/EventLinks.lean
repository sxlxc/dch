module

public import DCH.Merger.EventAttribution
public import DCH.Merger.Machine.Incidence
import Mathlib.Tactic

/-! Link real equality records to their exact mixed union edges. The
two sweeps use opposite directions for their half-open endpoint rules.
One includes a left-ray equality at the right end of a union edge, the
other includes a right-ray equality at its left end. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay PointerMachine FingerTree.Code FingerTree.Code.Flow
open scoped Classical

theorem adjacent_cut {U : Finset Point} {l r : Point} (edge : Adjacent (upperVertices U) l r) :
    ∃ a b : List Point, UpperChain U=a++l::r::b := by
  obtain ⟨pre,post,eq⟩ := List.append_of_mem (mem_upperChain.mpr edge.2.1)
  have last := Publish.previous_unique (b:=some l) upperVertex_x_injective (Publish.previous_of_cut eq) edge
  induction pre using List.reverseRecOn with
  | nil => simp at last
  | append_singleton xs q _ =>
    obtain rfl := Option.some.inj (by simpa using last : some q=some l)
    exact ⟨xs,post,by simpa [List.append_assoc] using eq⟩

namespace EventLinks

def mirrored : EventTag → Bool
  | .leftRay => true
  | _ => false

def coord (reverse : Bool) (x : ℝ) := if reverse then -x else x

def cells (loc : Point → ℕ) (reverse : Bool) (vs : List Point) : List Incidence.Cell :=
  (if reverse then vs.reverse else vs).map (fun p => (loc p,coord reverse p.1))

def tagCell (loc : Tagged → ℕ) (rev : Bool) (z : Tagged) : Incidence.Cell := (loc z,coord rev z.point.1)

private theorem bracket_cut (pre rest : List Incidence.Cell) (prev : Word) (x : ℝ) (l r : Incidence.Cell)
    (early : ∀ e ∈ pre, e.2 ≤ x) (left : l.2 ≤ x) (right : x < r.2) :
    Incidence.bracket prev x (pre++l::r::rest)=(.ptr l.1,.ptr r.1) := by
  induction pre generalizing prev with
  | nil => simp [Incidence.bracket,left.not_gt,right]
  | cons e pre ih =>
    simp only [List.cons_append,Incidence.bracket,ite_eq_right (early _ List.mem_cons_self).not_gt]
    exact ih _ (fun v h => early v (.tail _ h))

theorem bracket_of_edge {U : Finset Point} {l r : Point} (edge : Adjacent (upperVertices U) l r)
    (tag : EventTag) {x : ℝ} (within : tag.InSpan l r x) (loc : Point → ℕ) :
    Incidence.bracket .nil (coord (mirrored tag) x) (cells loc (mirrored tag) (UpperChain U)) =
      (if mirrored tag then (.ptr (loc r),.ptr (loc l)) else (.ptr (loc l),.ptr (loc r))) := by
  obtain ⟨a,b,cut⟩ := adjacent_cut edge
  have order := upperChain_increasing U
  rw [cut] at order
  have before := (List.pairwise_append.mp order).2.2
  have after := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).2).1
  have forward (hx : l.1 ≤ x) (xr : x < r.1) :
      Incidence.bracket .nil x (cells loc false (UpperChain U))=(.ptr (loc l),.ptr (loc r)) := by
    simp only [cells,cut,Bool.false_eq_true,ite_false,List.map_append,List.map_cons,coord]
    apply bracket_cut _ _ _ _ _ _ _ hx xr
    intro e h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact ((before _ hp _ List.mem_cons_self).le).trans hx
  cases tag with
  | finite => exact forward within.1.le within.2
  | rightRay => exact forward within.1 within.2
  | leftRay =>
    have rev : (UpperChain U).reverse=b.reverse++r::l::a.reverse := by simp [cut,List.append_assoc]
    simp only [mirrored,cells,ite_true,coord,rev,List.map_append,List.map_cons]
    apply bracket_cut _ _ _ _ _ _ _ (neg_le_neg within.2) (neg_lt_neg within.1)
    intro e h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact neg_le_neg (within.2.trans (after p (List.mem_reverse.mp hp)).le)

theorem Tagged.bridge_addresses {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    {z : Tagged} (emitted : z.Genuine S T) (loc : Point → ℕ) :
    ∃ l r : Point, Adjacent (upperVertices (S ∪ T : Finset Point)) l r ∧ Mixed S T l r ∧
      z.tag.InSpan l r z.point.1 ∧
      Incidence.bracket .nil (coord (mirrored z.tag) z.point.1) (cells loc (mirrored z.tag) (UpperChain (S∪T))) =
        (if mirrored z.tag then (.ptr (loc r),.ptr (loc l)) else (.ptr (loc l),.ptr (loc r))) := by
  obtain ⟨⟨l,r⟩,⟨adj,span,mixed⟩,_⟩ := z.unique_bridge gp dis emitted
  exact ⟨l,r,adj,mixed,span,bracket_of_edge adj _ span loc⟩

/-- A completed physical call on one direction of the event stream. The
right-facing and left-facing passes may reuse the same bytecode. -/
theorem initialize_partners {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (rev : Bool) (events : List Tagged) (loc : Point → ℕ) (addr : Tagged → ℕ)
    (valid : ∀ z ∈ events, z.Genuine S T ∧ mirrored z.tag=rev)
    (sorted : events.Pairwise (fun a b => coord rev a.point.1 ≤ coord rev b.point.1))
    (m : Memory) (un : (events.map addr).Nodup)
    (input : Incidence.Stream m.heap (events.map (tagCell addr rev)))
    (vertices : Incidence.Stream m.heap (cells loc rev (UpperChain (S∪T))))
    (p : m.regs 0=Incidence.head (events.map (tagCell addr rev))) (v : m.regs 1=Incidence.head (cells loc rev (UpperChain (S∪T))))
    (prev : m.regs 2=.nil) (zero : m.regs 3=.nil) :
    ∃ n : Memory, ∃ call : (machine Incidence.blocks).Call (Incidence.At 0 m) (Incidence.At 5 n),
      call.time ≤ 9*(events.length+(UpperChain (S∪T)).length)+1 ∧ call.space ≤ m.heap.keys.card ∧
      n.heap.keys=m.heap.keys ∧ ∀ z ∈ events, ∃ l r,
        Adjacent (upperVertices (S ∪ T : Finset Point)) l r ∧ Mixed S T l r ∧ z.tag.InSpan l r z.point.1 ∧
        Incidence.Written n.heap (addr z,if rev then (.ptr (loc r),.ptr (loc l)) else (.ptr (loc l),.ptr (loc r))) := by
  obtain ⟨n,c,time,space,keys,_,fields⟩ := Incidence.initialize_links _ _ m
    (by simpa [List.map_map,tagCell,Function.comp_def] using un) input vertices p v prev zero (List.pairwise_map.mpr sorted)
  refine ⟨n,c,?_,space,keys,?_⟩
  · cases rev <;> simpa [cells] using time
  · intro z hz
    obtain ⟨g,d⟩ := valid z hz
    obtain ⟨l,r,adj,mixed,span,link⟩ := Tagged.bridge_addresses gp dis g loc
    rw [d] at link
    exact ⟨l,r,adj,mixed,span,by simpa [tagCell,link] using fields _ (List.mem_map_of_mem (f:=tagCell addr rev) hz)⟩

end EventLinks
end DCH.Merger
