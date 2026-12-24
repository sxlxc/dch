module
public import DCH.Unified.Merger.ColumnRay.Windows
public import DCH.Unified.Merger.ColumnRay.Bank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

/-- Physical pad numbers alternate left/right within each layer. -/
def pad (p : TaggedPoint) : ℝ := match p.tag with
  | .boundary b => 1 + (boundaryIdx b).val
  | _ => 0

theorem field_five (v : Loc) :
    cacheRow v 5 = .scalar (pad v.point) ∧ cached v 5 = .scalar (pad v.point) := by
  exact ⟨rfl,rfl⟩

def West (v : Loc) := pad v.point ∈ ({1,3,5,7} : Set ℝ)
def East (v : Loc) := pad v.point ∈ ({2,4,6,8} : Set ℝ)
def Inner (v : Loc) := pad v.point = 0

structure Padding (vs l m r : List Loc) : Prop where
  parts : vs = l ++ m ++ r
  west : ∀ v ∈ l, West v
  inner : ∀ v ∈ m, Inner v
  east : ∀ v ∈ r, East v
  lsize : l.length ≤ 2
  rsize : r.length ≤ 2
  sorted : (m.map key).Pairwise (· < ·)

open CertRefine.PerturbBridge (wrap guardPt)
theorem lane_padding {I : Inputs} {H : Finset Point} {b : Bool} {lane vs : List Loc}
    (legal : I.Legal) (src : lane.map Loc.point = source I H b)
    (sub : vs.Sublist lane) : ∃ l m r, Padding vs l m r := by
  have h := sub.map Loc.point
  rw [src] at h
  have shape : ∃ (L R : List TaggedPoint), source I H b =
      L ++ (I.side b).map (real H b) ++ R ∧ L.length ≤ 2 ∧ R.length ≤ 2 ∧
      (∀ p ∈ L, pad p ∈ ({1,3,5,7} : Set ℝ)) ∧
      (∀ p ∈ R, pad p ∈ ({2,4,6,8} : Set ℝ)) := by
    cases b
    · refine ⟨[guardPt .outer false,guardPt .inner false],
        [guardPt .inner true,guardPt .outer true],?_,le_rfl,le_rfl,?_,?_⟩
      · simp [source,wrap,Inputs.side]
      all_goals norm_num [guardPt,pad,boundaryIdx]
    refine ⟨[guardPt .hidden false,guardPt .gate false],
      [guardPt .gate true,guardPt .hidden true],?_,le_rfl,le_rfl,?_,?_⟩
    · simp [source,wrap,Inputs.side]
    all_goals norm_num [guardPt,pad,boundaryIdx]
  obtain ⟨L,R,eq,ll,rr,west,east⟩ := shape
  rw [eq] at h
  obtain ⟨a,c,ac,ab,rc⟩ := List.sublist_append_iff.mp h
  obtain ⟨d,e,de,ld,me⟩ := List.sublist_append_iff.mp ab
  rw [de, List.append_assoc] at ac
  obtain ⟨l,t,rfl,rfl,mt⟩ := List.map_eq_append_iff.mp ac
  obtain ⟨m,r,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp mt
  refine ⟨l,m,r,?_⟩
  constructor
  · simp
  · exact fun _ u => west _ (ld.subset (List.mem_map_of_mem u))
  · intro v u
    obtain ⟨p,_,eq⟩ := List.mem_map.mp (me.subset (List.mem_map_of_mem u))
    rw [Inner,←eq]; cases b <;> by_cases hp : p ∈ H <;> simp [real,pad,hp]
  · exact fun _ u => east _ (rc.subset (List.mem_map_of_mem u))
  · simpa using ld.length_le.trans ll
  · simpa using rc.length_le.trans rr
  · have ord : (I.side b).Pairwise (fun p q => p.1 < q.1) := by
      cases b <;> simp only [Inputs.side, Bool.false_eq_true,↓reduceIte]
      · rw [legal.1];exact upperChain_increasing _
      rw [legal.2];exact upperChain_increasing _
    have pw := (ord.map (real H b)
      (S:=fun p q => p.pt.1 < q.pt.1) (fun _ _ h => h)).sublist me
    rw [List.pairwise_map] at pw ⊢;exact pw

end DCH.Unified.Merger.ColumnRay
