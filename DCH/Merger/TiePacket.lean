module

public import DCH.Merger.TiePriority
import Mathlib.Tactic

/-! A common splice lemma for a one-cell priority change and the actual patch. Only the fresh list must be encoded. Existing cells on the two unaffected pieces pass through untouched. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


variable {U B E : Finset Mark} {a b c l r : Mark} {u v : ℝ}
  {p q : Point} {R : Finset Point}

variable {H K : Finset Point} {I J : Inputs} {d : Bool} {L : List Point}
  {C : Coding R}

theorem inputs_ext {Y Z : Inputs} (d : Bool) (same : Y.side d=Z.side d)
    (other : Y.side (!d)=Z.side (!d)) : Y=Z := by
  rcases Y with ⟨a,b⟩
  rcases Z with ⟨c,e⟩
  cases d
  · exact congrArg₂ Inputs.mk same other
  · exact congrArg₂ Inputs.mk other same

theorem Coding.inject (C : Coding R) (one : p∈R) (two : q∈R)
    (eq : C.cell H d p=C.cell K d q) : p=q :=
  congrArg Mark.pt (C.injective (show mark H d p∈pool R from mem_pool.mpr one)
    (show mark K d q∈pool R from mem_pool.mpr two) eq)

theorem Coding.off (C : Coding R) (d : Bool) (same : ∀q,q≠p → (q∈H ↔ q∈K))
    {xs : List Point} (no : p∉xs) : xs.map (C.cell H d)=xs.map (C.cell K d) := by
  apply List.map_congr_left
  intro q m
  have h := same q (fun e => no (e ▸ m))
  simp only [cell,Function.comp_apply,mark,h]

theorem Coding.packet (C : Coding R) (sub : I.points⊆R) (next : J.points⊆R)
    (valid : J.Legal) (guard : Guarded I) (seen : p∈I.visible) (owner : leader I H p=d)
    {pre post packet : List Point}
    (cut : I.side d=pre++p::post) (left : p∉pre) (right : p∉post)
    (after : J.side d=pre++L++post) (load : packet=L.map (C.cell K d))
    (same : ∀q,q≠p → (q∈H ↔ q∈K))
    (fixed : (C.paint H I).side (!d)=(C.paint K J).side (!d))
    (shrink : upperClosure (J.side d).toFinset⊆upperClosure (I.side d).toFinset)
    (low : ∀q∈J.side d,q∈I.side d → q∈H → q∈K) :
    LegalReplace (C.paint H I) d (C.top I H p) packet ∧
      (C.paint H I).replace d (C.top I H p) packet=C.paint K J := by
  have pivot : C.top I H p=C.cell H d p := by simp only [top,cell,key,Function.comp_apply,owner]
  have present : p∈I.side d := by rw [cut]; exact List.mem_append_right _ List.mem_cons_self
  have nodup : C.cell H d p∉pre.map (C.cell H d) := by
    intro mem
    obtain ⟨q,m,eq⟩ := List.mem_map.mp mem
    have was : q∈I.side d := by rw [cut]; exact List.mem_append_left _ m
    exact left (C.inject (sub (side_in was)) (sub (side_in present)) eq ▸ m)
  have comm : (C.paint H I).replace d (C.top I H p) packet=C.paint K J := by
    apply inputs_ext d
    · rw [Solo.side_after,C.side,cut,pivot,List.map_append,List.map_cons,splice_at _ _ _ _ nodup,
        C.side,after,List.map_append,List.map_append,C.off d same left,C.off d same right,load]
    · rw [Solo.other_after,fixed]
  refine ⟨⟨?_,?_,comm.symm ▸ C.legal next valid K,?_⟩,comm⟩
  · rw [pivot,C.side]
    exact List.mem_map_of_mem present
  · rw [C.visible sub guard]
    exact List.mem_map_of_mem seen
  · rw [comm]
    exact C.shrink_side sub next shrink low

end DCH.Merger.Tie
