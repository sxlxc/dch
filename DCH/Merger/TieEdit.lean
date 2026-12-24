module

public import DCH.Merger.TiePacket
import Mathlib.Tactic

/-! At most two internal calls suffice. If the requested right occurrence is hidden, replacing the left record by one lower record exposes the right occurrence. The second call splices the public patch with default priorities. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


variable {U B E : Finset Mark} {a b c l r : Mark} {u v : ℝ}
  {p q : Point} {R : Finset Point}

variable {H K : Finset Point} {I J : Inputs} {d : Bool} {L : List Point}
  {C : Coding R}

local notation "after_" => I.replace d p L
local notation "mid_" => prepare I H d p
local notation "last_" => retire (prepare I H d p) d p
local notation "before_" => Coding.paint C H I
local notation "during_" => Coding.paint C (prepare I H d p) I
local notation "return_" => Coding.paint C (retire (prepare I H d p) d p) (I.replace d p L)

def Coding.lower (C : Coding R) (p : Point) := C.send ⟨p,.low⟩
def Coding.encode (C : Coding R) (d : Bool) (L : List Point) := L.map (C.cell ∅ d)

theorem Coding.lower_edit (C : Coding R) (ok : Flags I H) (valid : I.Legal)
    (guard : Guarded I) (sub : I.points⊆R) (legal : LegalReplace I d p L)
    (diff : leader I H p≠d) :
    LegalReplace (C.paint H I) false (C.top I H p) [C.lower p] ∧
      (C.paint H I).replace false (C.top I H p) [C.lower p]=C.paint mid_ I := by
  obtain ⟨_,owner,m,_,_⟩ := ok.hidden legal.present diff
  obtain ⟨pre,post,old⟩ := List.append_of_mem m
  have inc := (BaseChain.of_canonical valid.1).increasing
  rw [old] at inc
  have left : p∉pre := fun h => ((List.pairwise_append.mp inc).2.2 p h p List.mem_cons_self).false
  have right : p∉post := fun h => ((List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).1 p h).false
  rw [prepare,ite_eq_right diff]
  refine C.packet sub sub valid guard legal.exposed owner (L:=[p]) old left right
    (by rw [List.append_assoc,List.singleton_append];exact old) ?_ ?_ rfl Set.Subset.rfl ?_
  · simp [lower,cell,mark]
  · intro q ne;simp [ne]
  · exact fun _ _ _ h => Finset.mem_insert_of_mem h

theorem Coding.patch_edit (C : Coding R) (ok : Flags I H) (valid : I.Legal)
    (guard : Guarded I) (sub : I.points⊆R) (legal : LegalReplace I d p L)
    (next : (after_).points⊆R) (gone : p∉L) :
    LegalReplace (C.paint mid_ I) d (C.top I mid_ p) (C.encode d L) ∧
      (C.paint mid_ I).replace d (C.top I mid_ p) (C.encode d L)=C.paint last_ after_ := by
  obtain ⟨pre,post,cut⟩ := split valid legal gone
  refine C.packet sub next legal.result guard legal.exposed (ok.target legal.present)
    cut.old cut.left cut.right cut.after ?_ (fun q ne => (retire_other ne).symm) ?_ legal.shrinking ?_
  · apply List.map_congr_left
    intro q m
    by_cases side : d=true
    · simp only [cell,Function.comp_apply,mark,side,↓reduceIte]
    have no : q∉last_ := by
      rw [retire_other (show q≠p from fun e => gone (e ▸ m))]
      intro h
      have past := ok.in_left legal.present q h
      exact cut.fresh _ m (by simpa [Inputs.side,side] using past)
    simp [cell,mark,no]
  · cases d <;> rfl
  · intro q mq _ low
    exact (retire_other (show q≠p from fun e => erased valid legal gone (e ▸ mq))).mpr low

end DCH.Merger.Tie
