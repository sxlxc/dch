module
public import DCH.Unified.Merger.DisjointCoreFront.OwnerSpan
public import DCH.Unified.Merger.DisjointCoreFront.Neighbors
public import DCH.Merger.BuildBypasses
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DisjointCore PerturbCmp
open TieBookWrapper (Heap)
open scoped Classical

variable {x : Data} {I : Inputs} {H : Finset Point} {u : Point → ℕ} {r : ℕ}
  {h : Heap} {v lo hi : Loc} {o : OwnerRec}

def byContact (x : Data) (v : Loc) (d : Bool) :=
  (owners x).toFinset.filter fun o => o.dst d = v

def bySource (x : Data) (v : Loc) (d : Bool) :=
  (owners x).toFinset.filter fun o => o.src d = v

def incidentOwners (x : Data) (v : Loc) := byContact x v false ∪ byContact x v true

def crossingOwners (x : Data) (lo v hi : Loc) :=
  (bySource x lo false ∪ bySource x v false) ∪ (bySource x v true ∪ bySource x hi true)

def damageOwners (x : Data) (lo v hi : Loc) :=
  incidentOwners x v ∪ crossingOwners x lo v hi

theorem incidentOwners_card (l : Logical x I H u) (v : Loc) :
    (incidentOwners x v).card ≤ 2 := by
  have small (d) : (byContact x v d).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a b ma mb
    obtain ⟨p,q⟩ := Finset.mem_filter.mp ma
    obtain ⟨s,t⟩ := Finset.mem_filter.mp mb
    exact owner_unique l (List.mem_toFinset.mp p) (List.mem_toFinset.mp s) (q.trans t.symm)
  exact (Finset.card_union_le ..).trans (Nat.add_le_add (small false) (small true))

theorem crossingOwners_card (g : Graph x r h) (l : Logical x I H u) (lo v hi : Loc) :
    (crossingOwners x lo v hi).card ≤ 4 := by
  have small (w d) : (bySource x w d).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a b ma mb
    obtain ⟨p,q⟩ := Finset.mem_filter.mp ma
    obtain ⟨s,t⟩ := Finset.mem_filter.mp mb
    exact owner_source_unique g l (List.mem_toFinset.mp p) (List.mem_toFinset.mp s) (q.trans t.symm)
  exact (Finset.card_union_le ..).trans (Nat.add_le_add
    ((Finset.card_union_le ..).trans (Nat.add_le_add (small lo false) (small v false)))
    ((Finset.card_union_le ..).trans (Nat.add_le_add (small v true) (small hi true))))

theorem damageOwners_card (g : Graph x r h) (l : Logical x I H u) (lo v hi : Loc) :
    (damageOwners x lo v hi).card ≤ 6 :=
  (Finset.card_union_le ..).trans (Nat.add_le_add
    (incidentOwners_card l v) (crossingOwners_card g l lo v hi))

def savedEntries (x : Data) (lo v hi : Loc) (t : Params) (J : Inputs) (view : SpliceView) :=
  (((damageOwners x lo v hi ×ˢ (Finset.univ : Finset Bool)).image fun pair =>
    let o := pair.1
    RemoveBridges.pairEntry (J.side o.left.side).toFinset (J.side o.right.side).toFinset
      view (o.edge t) (o.leftSrc.eval t,o.rightSrc.eval t) pair.2).eraseNone)

theorem savedEntries_card (g : Graph x r h) (l : Logical x I H u) (lo v hi : Loc)
    (t : Params) (J : Inputs) (view : SpliceView) :
    (savedEntries x lo v hi t J view).card ≤ 12 := by
  apply (Finset.card_eraseNone_le _).trans
  apply le_trans Finset.card_image_le
  rw [Finset.card_product]
  have := damageOwners_card g l lo v hi
  simp;omega

theorem incident_of_jump (l : Logical x I H u) {b d : Bool} {i j : ℕ}
    (hit : x.jump b i d = some j) (pos : (x.lane b)[j]? = some v) :
    ∃ o ∈ incidentOwners x v, (x.lane b)[i]? = some (o.src d) ∧ o.dst d = v := by
  obtain ⟨s,m,o,n,_,_,_,src,dst⟩ := l.bypasses _ _ _ _ hit
  have eq := Option.some.inj (dst.symm.trans pos)
  have mem : o ∈ byContact x v d := Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨s,m,n⟩),eq⟩
  refine ⟨o,Finset.mem_union.mpr ?_,src,eq⟩
  cases d
  · exact .inl mem
  exact .inr mem

end DCH.Unified.Merger.DisjointCoreFront
