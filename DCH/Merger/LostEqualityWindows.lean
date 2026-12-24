module

public import DCH.Merger.LostEqualitySlots

/-! A reversed streak can write a pivot slot only when the inward
source neighbor lies strictly inside the streak. Consequently the two
wings of a local certificate update cannot write any key of its middle,
including both shared boundary sites. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.LostEquality
open Historical Set Overlay
open scoped Classical
variable {S V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "E" => EdgeEquality S V G
local notation "End" => SiteEnd S V G

theorem rows_append (faces : E→Option (Point×Point)) {a b c : End} (l : Sites table a b) (r : Sites table b c) :
    rows faces (l.append r)=rows faces l++rows faces r := by
  induction l with
  | done => rfl
  | step cell _ ih => cases cell <;> simp only [Sites.append,rows,ih,List.append_assoc]

def nextTo (V : Finset Point) (p : Point) (d : Bool) (z : Point) :=
  if d then Adjacent (upperVertices V) p z else Adjacent (upperVertices V) z p

theorem next_unique {p z t : Point} {d : Bool} (a : nextTo V p d z) (b : nextTo V p d t) : z=t := by
  by_contra ne
  cases d
  · rcases edges_ordered upperVertex_x_injective a b (show (z,p)≠(t,p) from fun h => ne (Prod.mk.inj h).1) with h|h
    · exact b.2.2.1.not_ge h
    · exact a.2.2.1.not_ge h
  · rcases edges_ordered upperVertex_x_injective a b (show (p,z)≠(p,t) from fun h => ne (Prod.mk.inj h).2) with h|h
    · exact a.2.2.1.not_ge h
    · exact b.2.2.1.not_ge h

theorem boundary_neighbor (faces : E→Option (Point×Point)) (valid : ∀e,Facing e (faces e)) {lo hi : E} {v : Entry E}
    (mem : v∈boundary faces lo hi) : ∃z,nextTo V v.pivot v.right z ∧ z.1∈Ioo lo.point.1 hi.point.1 := by
  rcases List.mem_append.mp mem with ml|mr
  · cases h : faces lo with
    | none => simp [writeLeft,h] at ml
    | some ab =>
      have spec := valid lo;rw [h] at spec
      simp only [writeLeft,h] at ml
      split at ml
      next in_ => obtain rfl := List.mem_singleton.mp ml;exact ⟨ab.2,spec.1,spec.2.2,in_⟩
      next => contradiction
  · cases h : faces hi with
    | none => simp [writeRight,h] at mr
    | some ab =>
      have spec := valid hi;rw [h] at spec
      simp only [writeRight,h] at mr
      split at mr
      next in_ => obtain rfl := List.mem_singleton.mp mr;exact ⟨ab.1,spec.1,in_,spec.2.1⟩
      next => contradiction

theorem row_neighbor (faces : E→Option (Point×Point)) (valid : ∀e,Facing e (faces e)) {a b : End}
    (ss : Sites table a b) {v : Entry E} (mem : v∈rows faces ss) : ∃z,nextTo V v.pivot v.right z ∧ z.1∈Ioo a.point.1 b.point.1 := by
  induction ss with
  | done => contradiction
  | @step a m b cell tail ih =>
    have later (mem : v∈rows faces tail) : ∃z,nextTo V v.pivot v.right z ∧ z.1∈Ioo a.point.1 b.point.1 := by
      obtain ⟨z,edge,low,high⟩ := ih mem
      exact ⟨z,edge,cell.width.trans low,high⟩
    cases cell with
    | forward => exact later mem
    | reverse lo hi width neg =>
      rcases List.mem_append.mp mem with left|right
      · obtain ⟨z,edge,low,high⟩ := boundary_neighbor faces valid left
        exact ⟨z,edge,low,high.trans_le tail.order⟩
      · exact later right

theorem separate_rows (faces : E→Option (Point×Point)) (valid : ∀e,Facing e (faces e)) {a b c d : End}
    (l : Sites table a b) (r : Sites table c d) (order : b.point.1≤c.point.1) {x y : Entry E}
    (mx : x∈rows faces l) (my : y∈rows faces r) : (x.pivot,x.right)≠(y.pivot,y.right) := by
  rintro eq
  obtain ⟨p,ep,_,hi⟩ := row_neighbor faces valid l mx
  obtain ⟨q,eq_,lo,_⟩ := row_neighbor faces valid r my
  obtain ⟨px,dir⟩ := Prod.mk.inj eq
  have uniq := next_unique (px ▸ dir ▸ ep) eq_
  exact (hi.trans_le order).not_ge (uniq ▸ lo.le)

def Entry.key {α} (e : Entry α) := (e.pivot,e.right)

theorem unique_keys (faces : E→Option (Point×Point)) (valid : ∀ e,Facing e (faces e)) {a b : End}
    (ss : Sites table a b) : ((rows faces ss).map Entry.key).Nodup := by
  induction ss with
  | done => simp [rows]
  | @step a c b cell tail ih =>
    cases cell with
    | forward => exact ih
    | reverse lo hi width neg =>
      rw [rows,List.map_append,List.nodup_append]
      refine ⟨?_,ih,?_⟩
      · cases h : faces lo <;> cases k : faces hi <;> simp only [boundary,writeLeft,writeRight,h,k] <;>
          (try split_ifs) <;> simp [Entry.key]
      · intro x hx y hy eq
        obtain ⟨u,mu,rfl⟩ := List.mem_map.mp hx
        obtain ⟨v,mv,rfl⟩ := List.mem_map.mp hy
        let one : Sites table (.equality lo) (.equality hi) := .step (.reverse lo hi width neg) (.done _)
        exact separate_rows faces valid one tail le_rfl (by simpa only [one,rows,List.append_nil] using mu) mv eq

end DCH.Merger.LostEquality
