module
public import DCH.Unified.Merger.DisjointCoreFront.Clear
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete DisjointCore
open TaggedBridgeSearch PointerBridgeSearch
open MergerReplace.Search (atAddr model)
open TieBookWrapper (Heap Split)
open scoped Classical

variable {x : Data} {I : Inputs} {H : Finset Point} {u : Point → ℕ} {r : ℕ}
  {h f : Heap} {o : OwnerRec} {z : SiteData} {v : Loc} {b d : Bool} {i : ℕ}

theorem lane_side (g : Graph x r h) (m : v ∈ x.lane b) : v.side = b := by
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp m
  exact ((g.lanes b).cells k hk).1

theorem locate_node (g : Graph x r h) (m : v ∈ x.all) :
    ∃ i, i < (path x v.side).length ∧ (x.lane v.side)[i]? = some v ∧
      addr x v.side i = v.node := by
  have mem : v ∈ x.lane v.side := by
    rcases List.mem_append.mp m with a|a
    · rw [lane_side g (b:=false) a];exact a
    rw [lane_side g (b:=true) a];exact a
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp mem
  exact ⟨j,by simpa [path,model] using hj,List.getElem?_eq_some_iff.mpr ⟨hj,e⟩,
    by simp [addr,nodes,atAddr,hj,e]⟩

theorem owner_access (g : Graph x r h) (m : z ∈ x.both) (own : z.owner = some o) :
    (∃ p q, h.lookup z.addr = some (siteRow z p q)) ∧
    h.lookup o.addr = some (ownerRow o z.addr) ∧ ∀ d, o.src d ∈ x.all := by
  have mem : ∃ a, z ∈ x.archive a := by
    rcases List.mem_append.mp m with a|a
    · exact ⟨false,a⟩
    exact ⟨true,a⟩
  obtain ⟨a,n⟩ := mem
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp n
  obtain ⟨lk,_,_,_,rows⟩ := (g.resident a).rows j hj
  obtain ⟨rd,_,_,left,right⟩ := rows o own
  exact ⟨⟨_,_,lk⟩,rd,fun d => by cases d <;> assumption⟩

def cutSource (x : Data) (o : OwnerRec) (d : Bool) (i : ℕ) :=
  cleared x (o.src d).side i d

theorem cutSource_subset {j k : ℕ} {a : Bool} (hit : (cutSource x o d i).jump b j a = some k) :
    x.jump b j a = some k := by
  simp only [cutSource,cleared,rewire,Function.update_apply] at hit
  split at hit
  · subst b
    rw [setBypass] at hit
    split at hit
    · contradiction
    exact hit
  exact hit

theorem cutSource_no_target (g : Graph x r h) (l : Logical x I H u) (m : o ∈ owners x)
    (src : (x.lane (o.src d).side)[i]? = some (o.src d)) {j k : ℕ}
    (hit : (cutSource x o d i).jump b j d = some k) :
    (x.lane b)[k]? ≠ some (o.dst d) := by
  intro target
  obtain ⟨s,m',v,n,_,_,_,a,c⟩ := l.bypasses _ _ _ _ (cutSource_subset hit)
  have e : v = o := owner_unique l (d:=d) (List.mem_filterMap.mpr ⟨s,m',n⟩) m
    (Option.some.inj (c.symm.trans target))
  subst v
  have side := lane_side g (List.mem_of_getElem? a)
  subst b
  obtain ⟨hj,p⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨hi,q⟩ := List.getElem?_eq_some_iff.mp src
  have eq := (lane_nodup g _).getElem_inj_iff.mp (p.trans q.symm)
  subst j
  simp [cutSource,cleared,rewire,setBypass] at hit

end DCH.Unified.Merger.DisjointCoreFront
