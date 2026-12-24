module

public import DCH.Merger.Machine.BridgeIncidentSeeds

/-! At most one certified old record is needed on either side of the
pivot. Distinct old event tags may name the same mixed bridge. Any one
of their genuine source pairs gives the geometric protection. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set BypassTable Overlay
open scoped Classical

theorem IncidentSeed.adjacent {V S p} (s : IncidentSeed V S p) :
    Adjacent (upperVertices (V∪S : Finset Point)) s.edge.1 s.edge.2 := by
  cases s with
  | left _ _ _ _ adj _ => exact adj
  | right _ _ _ _ adj _ => exact Finset.union_comm S V ▸ adj

structure SeedPacket (V S : Finset Point) (p : Point) where
  rows : List (IncidentSeed V S p)
  bounded : rows.length≤2
  unique : (rows.map IncidentSeed.edge).Nodup
  incident : ∀ x y : Point, Adjacent (upperVertices (V∪S : Finset Point)) x y → Mixed V S x y →
    (x=p ∨ y=p) → ∃ u∈rows,u.edge=(x,y)

private theorem facing_exists {S T : Finset Point} {l r : Point} (gp : GeneralPosition (S∪T : Finset Point))
    (dis : Disjoint S T) (edge : Adjacent (upperVertices (S∪T : Finset Point)) l r) (ls : l∈S) (rt : r∈T) :
    ∃ a b,BridgeEvent S T l r a b := by
  rcases tag_cover gp dis edge ls rt with ⟨z,g,span⟩|⟨a,b,ev,_⟩
  · rcases assigned_facing gp dis g edge span with ⟨_,_,ev⟩|⟨wrong,_⟩
    · exact ev
    · exact (Finset.disjoint_left.mp dis ls wrong).elim
  · exact ⟨a,b,ev⟩

private theorem common_start {U : Finset Point} {x y a b : Point}
    (l : Adjacent (upperVertices U) x y) (r : Adjacent (upperVertices U) a b) (eq : x=a) : (x,y)=(a,b) := by
  subst a
  exact Prod.ext rfl (upperVertex_x_injective l.2.1 r.2.1 ((l.2.2.2 b r.2.1 r.2.2.1).antisymm (r.2.2.2 y l.2.1 l.2.2.1)))

private theorem common_end {U : Finset Point} {x y a b : Point}
    (l : Adjacent (upperVertices U) x y) (r : Adjacent (upperVertices U) a b) (eq : y=b) : (x,y)=(a,b) := by
  subst b
  exact Prod.ext (upperVertex_x_injective l.1 r.1 <| le_antisymm
    (le_of_not_gt (fun bad => l.2.2.1.not_ge (r.2.2.2 x l.1 bad)))
    (le_of_not_gt (fun bad => r.2.2.1.not_ge (l.2.2.2 a r.1 bad)))) rfl

theorem SeedPacket.exists_geometric {V S : Finset Point} (gp : GeneralPosition (V∪S : Finset Point))
    (dis : Disjoint V S) {p : Point} (present : p∈V) : Nonempty (SeedPacket V S p) := by
  let select (side : Bool) := if h : ∃ u : IncidentSeed V S p,(if side then u.edge.1 else u.edge.2)=p then some h.choose else none
  have found {u : IncidentSeed V S p} (side : Bool) (pos : (if side then u.edge.1 else u.edge.2)=p) :
      ∃ v∈(select side).toList,v.edge=u.edge := by
    have h : ∃ v : IncidentSeed V S p,(if side then v.edge.1 else v.edge.2)=p := ⟨u,pos⟩
    have e := h.choose_spec
    refine ⟨h.choose,by simp [select,h],?_⟩
    cases side
    · exact common_end h.choose.adjacent u.adjacent (e.trans pos.symm)
    · exact common_start h.choose.adjacent u.adjacent (e.trans pos.symm)
  have at_ {side u} (mem : select side=some u) : (if side then u.edge.1 else u.edge.2)=p := by
    by_cases h : ∃ w : IncidentSeed V S p,(if side then w.edge.1 else w.edge.2)=p
    · have eq : h.choose=u := Option.some.inj (by simpa only [select,h,↓reduceDIte] using mem)
      exact eq ▸ h.choose_spec
    · simp [select,h] at mem
  let us := (select false).toList++(select true).toList
  refine ⟨⟨us,?_,?_,?_⟩⟩
  · dsimp only [us];cases select false <;> cases select true <;> simp
  · dsimp only [us]
    cases l : select false <;> cases r : select true <;> simp only [Option.toList_none,Option.toList_some,List.nil_append,List.append_nil,
      List.cons_append,List.map_cons,List.map_nil,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil,or_false,not_false_eq_true,and_true]
    next a b =>
      intro eq
      have same := (at_ l).trans ((at_ r).symm)
      exact a.adjacent.2.2.1.ne (congrArg Prod.fst ((congrArg Prod.fst eq).trans same.symm))
  · intro x y edge mix touch
    rcases touch with rfl|rfl
    · have ys : y∈S := mix.elim (fun m => m.2.2.1) (fun m => (m.2.1 present).elim)
      obtain ⟨a,b,ev⟩ := facing_exists gp dis edge present ys
      obtain ⟨v,h,eq⟩ := found (u:=.left y a b ys edge ev) true rfl
      exact ⟨v,List.mem_append_right _ h,eq⟩
    · have xs : x∈S := mix.elim (fun m => (m.2.2.2 present).elim) (fun m => m.1)
      have swap : Adjacent (upperVertices (S∪V : Finset Point)) x y := Finset.union_comm V S ▸ edge
      obtain ⟨a,b,ev⟩ := facing_exists (Finset.union_comm V S ▸ gp) dis.symm swap xs present
      obtain ⟨v,h,eq⟩ := found (u:=.right x a b xs swap ev) false rfl
      exact ⟨v,List.mem_append_left _ h,eq⟩

namespace SeedPacket
variable {V S : Finset Point} {p : Point} (P : SeedPacket V S p)

def fixed := (P.rows.map IncidentSeed.fixedPair).toFinset
def edited (v : SpliceView) := (P.rows.filterMap (IncidentSeed.editedPair v)).toFinset
def boundaries (v : SpliceView) := (P.rows.flatMap (IncidentSeed.boundary v)).toFinset

theorem small (v : SpliceView) : (P.edited v∪P.fixed).card≤4 := by
  have a : (P.edited v).card≤P.rows.length := (List.toFinset_card_le _).trans (List.length_filterMap_le ..)
  have b : P.fixed.card≤P.rows.length := (List.toFinset_card_le _).trans (List.length_map ..).le
  have bound := P.bounded
  exact (Finset.card_union_le ..).trans (by omega)

theorem boundary_small (v : SpliceView) : (P.boundaries v).card≤8 := by
  have group (us : List (IncidentSeed V S p)) : (us.flatMap (IncidentSeed.boundary v)).length≤4*us.length := by
    induction us with
    | nil => simp
    | cons u us ih => have := u.boundary_count v;simp only [List.flatMap_cons,List.length_append,List.length_cons];omega
  exact (List.toFinset_card_le _).trans ((group _).trans (by have := P.bounded;omega))

end SeedPacket
end DCH.Merger.Physical.BridgeCode
