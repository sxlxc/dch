module

public import DCH.Merger.Machine.RemovalIndices
import Mathlib.Tactic

/-! The keys added by discovery are precisely those of the union handles
for previously absent coordinates. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource.RemovalModel
open PointerMachine FingerTree.Code SourceSplice SharedHandle Alignment Creation Register
open scoped Classical

variable {d : Bool} {s m n : Memory} {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item}
    {pre : List Cell} {old : Cell} {post xs : List Cell} {ids : Cell→ℕ} {pkt : List (Point×ℕ)}
local notation "Ctx" => Context d s m n I dir l r A B es pre old post xs ids pkt

theorem Context.survivors (c : Ctx) {p : Point} (hp : p∈(c.A'++c.B').map Cell.point) (seen : p∈I.visible) : p∈c.next.visible := by
  by_cases eq : p=old.point
  · subst p
    have was : old.point∈c.next.points := by
      have lft : c.A'.map Cell.point=c.next.left := c.nextSide false
      have rgt : c.B'.map Cell.point=c.next.right := c.nextSide true
      simpa only [List.map_append,lft,rgt,List.mem_append,Inputs.points,Finset.mem_union,List.mem_toFinset] using hp
    rw [(c.legal.retained_coordinate was).2.1];exact seen
  · exact c.legal.survivors seen eq

def newly (src : Cell→Option Old) (xs : List Cell) := xs.filter (fun q => (src q).isNone)

theorem newly_count (src : Cell→Option Old) (xs : List Cell) : (newly src xs).length=newCount src xs := by
  induction xs with
  | nil => rfl
  | cons q qs ih => cases h : src q <;> simp_all [newly,newCount,count,Nat.add_comm]

theorem Context.keys (c : Ctx) : n.heap.keys=m.heap.keys∪((newly c.src xs).map ids).toFinset := by
  let born := ((newly c.src xs).map ids).toFinset
  have classification {v : Cell} : v∈newly c.src xs ↔ v∈xs ∧ c.src v=none := by simp [newly]
  have nd : ((newly c.src xs).map ids).Nodup := (List.filter_sublist (p:=fun q => (c.src q).isNone)).map ids |>.nodup c.run.unique
  have dis : Disjoint m.heap.keys born := by
    apply Finset.disjoint_left.mpr;intro i old_ mem
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    obtain ⟨hx,abs⟩ := classification.mp hv
    exact c.run.fresh v hx abs old_
  have inc : m.heap.keys∪born ⊆ n.heap.keys := by
    intro i hi;rcases Finset.mem_union.mp hi with before|assigned
    · obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp before))
      exact Retained.read_live (c.run.patch.previous i (row 8) (by simp [FingerTree.Code.read,lk]))
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp assigned)
      exact Retained.read_live (c.run.rows _ (classification.mp hv).1).valid.primary
  apply Eq.symm;apply Finset.eq_of_subset_of_card_le inc
  rw [Finset.card_union_of_disjoint dis,c.run.size]
  simp only [born,List.toFinset_card_of_nodup nd,List.length_map,newly_count,Context.src,le_refl]

end DCH.Merger.Physical.TwoSource.RemovalModel
