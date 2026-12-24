module

public import DCH.Incremental.Range
public import DCH.Incremental.Window
public import DCH.Incremental.BatchEdit
import Mathlib.Tactic

/-! Insertion at an arbitrary abscissa. Erase the hidden interval and
install at most three records: two relinked endpoints and the new vertex. -/

@[expose] public section
noncomputable section
namespace DCH.Incremental
open Merger RBTree RBNode

def patches (p : Point) (l r : Option Neighbors) : List Neighbors :=
  let a := l.map Neighbors.point
  let b := r.map Neighbors.point
  ⟨a,p,b⟩ :: ((l.toList ++ r.toList).map (relink p a b))

def publish (T : Tree) (p : Point) : Tree × ℕ :=
  let (left,i) := boundary true (keep true p) T
  let (right,j) := boundary false (keep false p) T
  let (gone,k) := obsolete p T
  let (rest,m) := removeMany gone T
  let (result,n) := writeMany (patches p left right) rest
  (result,i+j+k+m+n+4)

def addPoint (T : Tree) (p : Point) : Tree × ℕ :=
  let (b,i) := bracket T p
  if b.above p then
    let (res,n) := publish T p
    (res,i+n+1)
  else (T,i+1)

private theorem patch_count (p : Point) (l r : Option Neighbors) : (patches p l r).length ≤ 3 := by
  cases l <;> cases r <;> simp [patches]

private theorem gone_iff {T S p} (rep : Rep T S) (fresh : p ∉ S)
    (pv : p ∈ upperVertices (insert p S : Finset Point)) {v : Neighbors} :
    v ∈ (obsolete p T).1 ↔ v ∈ T ∧ v.point ∉ upperVertices (insert p S : Finset Point) := by
  rw [obsolete_spec rep fresh,List.mem_filter,RBNode.mem_toList]
  apply and_congr_right
  intro h
  have ne : v.point ≠ p := fun eq => fresh (eq ▸ upperVertices_subset _ (rep.valid _ h).vertex)
  have col (vis : v.point ∈ upperVertices (insert p S : Finset Point)) : key v ≠ p.1 :=
    fun eq => ne (upperVertex_x_injective vis pv eq)
  have l := keep_iff rep fresh true h
  have r := keep_iff rep fresh false h
  simp only [Bool.false_eq_true,reduceIte] at l r
  cases hl : keep true p v <;> cases hr : keep false p v <;> simp_all; grind

theorem publish_correct {T S p} (rep : Rep T S) (fresh : p ∉ S)
    (pv : p ∈ upperVertices (insert p S : Finset Point)) :
    Rep (publish T p).1 (insert p S) := by
  let A := upperVertices S
  let B := upperVertices (insert p S : Finset Point)
  let l := endRecord true T p
  let r := endRecord false T p
  let a := endPoint true T p
  let b := endPoint false T p
  let pivot := Neighbors.mk a p b
  let xs := patches p l r
  let gone := (obsolete p T).1
  let u := (removeMany gone T).1
  let w := (writeMany xs u).1
  have removeOK := removeMany_spec gone T rep.wf T.size le_rfl
  have emit := writeMany_spec xs removeOK.1 (u.size+xs.length) le_rfl
  have inGone (v : Neighbors) : v ∈ gone ↔ v ∈ T ∧ v.point ∉ B := gone_iff rep fresh pv
  have uniq {v z : Neighbors} (h : v ∈ T) (h' : z ∈ T) (eq : key v = key z) : v = z :=
    rep.wf.out.1.unique h h' (compare_eq_iff_eq.mpr eq)
  have remain (v : Neighbors) : v ∈ u ↔ v ∈ T ∧ v.point ∈ B := by
    rw [show u = _ from rfl,removeOK.2.1]
    constructor
    · rintro ⟨vt,absent⟩
      exact ⟨vt,by_contra (fun hn => absent v ((inGone v).mpr ⟨vt,hn⟩) rfl)⟩
    · rintro ⟨vt,vis⟩
      exact ⟨vt,fun z hz eq => (inGone z).mp hz |>.2 (uniq vt ((inGone z).mp hz).1 eq ▸ vis)⟩
  have endpoint {s : Bool} {v : Neighbors} (h : v ∈ endRecord s T p) : v ∈ T ∧ v.point ∈ B := by
    obtain ⟨vt,test⟩ := (keep_best rep fresh s).1 v h
    exact ⟨vt,((keep_iff rep fresh s vt).mp test).2⟩
  have inXs (v : Neighbors) : v ∈ xs ↔ v = pivot ∨
      ∃ z, (z ∈ l ∨ z ∈ r) ∧ relink p a b z = v := by
    simp [xs,patches,pivot,a,b,l,r,endPoint]; grind
  have valid (v : Neighbors) (vm : v ∈ w) : v.Valid (insert p S) := by
    rcases emit.2.2.1 v vm with write | ⟨old,diff⟩
    · rcases (inXs v).mp write with rfl | ⟨z,zmem,rfl⟩
      · exact pivot_valid rep fresh pv
      · obtain ⟨zt,zv⟩ := zmem.elim (@endpoint true z) (@endpoint false z)
        exact relink_valid rep fresh pv zt zv
    · obtain ⟨vt,vis⟩ := (remain v).mp old
      have noEnd {o : Option Neighbors} (incl : ∀ z ∈ o, z ∈ l ∨ z ∈ r) :
          v.point ∉ o.map Neighbors.point := by
        rintro hm
        obtain ⟨z,hz,eq⟩ := Option.mem_map.mp hm
        exact diff _ ((inXs _).mpr (.inr ⟨z,incl z hz,rfl⟩)) (congrArg Prod.fst eq.symm)
      have na : v.point ∉ a := noEnd (o := l) (fun _ z => .inl z)
      have nb : v.point ∉ b := noEnd (o := r) (fun _ z => .inr z)
      simpa [relink,show endPoint true T p = a from rfl,show endPoint false T p = b from rfl,na,nb] using
        relink_valid rep fresh pv vt vis
  refine ⟨emit.1,valid,?_⟩
  intro q hq
  have existsKey : q.1 ∈ keys w := by
    change q.1 ∈ keys (writeMany xs u).1
    rw [emit.2.1]
    by_cases eq : q = p
    · apply Finset.mem_union_left
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨pivot,(inXs _).mpr (.inl rfl),congrArg Prod.fst eq.symm⟩)
    · have mem := (Finset.mem_insert.mp (upperVertices_subset _ hq)).resolve_left eq
      have old := mem_vertexFinset.mp (JoinDelete.visible_in_child (Finset.subset_insert ..) mem
        (mem_vertexFinset.mpr hq))
      obtain ⟨v,hv,rfl⟩ := rep.complete q old
      exact Finset.mem_union_right _ (mem_keys.mpr ⟨v,(remain v).mpr ⟨hv,hq⟩,rfl⟩)
  obtain ⟨v,hv,eq⟩ := mem_keys.mp existsKey
  exact ⟨v,hv,upperVertex_x_injective (valid v hv).vertex hq eq⟩

theorem addPoint_correct {T S} (rep : Rep T S) {p : Point} (fresh : p ∉ S) :
    Rep (addPoint T p).1 (insert p S) := by
  by_cases h : (bracket T p).1.above p = true
  · have pv := (upperVertex_iff_erase (Finset.mem_insert_self p S)).mpr (by
      rw [Finset.erase_insert fresh]; exact (bracket_correct rep p).mp h)
    simpa only [addPoint,h,reduceIte] using publish_correct rep fresh pv
  · have hc := hidden_singleton_closure (not_not.mp (fun hn => h ((bracket_correct rep p).mpr hn)))
    have eq : upperVertices (insert p S : Finset Point) = upperVertices S := congrArg (Set.extremePoints ℝ) hc
    simp only [addPoint,ite_eq_right_iff.mpr (fun e => (h e).elim)]
    refine ⟨rep.wf,fun v hv => ?_,fun q hq => rep.complete q (eq ▸ hq)⟩
    simpa only [valid_links,eq] using rep.valid v hv

end DCH.Incremental
