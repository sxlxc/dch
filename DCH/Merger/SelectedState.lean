module

public import DCH.Merger.Initialize
import Mathlib.Tactic

/-! # Concrete selected certificates at creation

Each public record stores three points: the inner origin, its left exit, and
its right exit. All fields are produced from the input lists. Greedy selection
on these records agrees with maximal selection on geometric certificates.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open scoped Classical

structure Selected where
  origin : Point
  left : Point
  right : Point

def Selected.ofCertificate {S T H} (c : PointCertificate S T H) : Selected := ⟨c.origin,c.left,c.right⟩

def selectTail (p : Selected) : List Selected → List Selected
  | [] => []
  | c::L => if p.right.1 < c.left.1 then c::selectTail c L else selectTail p L

def selectRecords : List Selected → List Selected
  | [] => []
  | c::L => c::selectTail c L

private theorem selectTail_map {S T H} (p : PointCertificate S T H) (L : List (PointCertificate S T H)) :
    selectTail (.ofCertificate p) (L.map Selected.ofCertificate) =
    (p.following L).1.map Selected.ofCertificate := by
  induction L generalizing p with
  | nil => rfl
  | cons c L ih =>
    by_cases h : p.right.1 < c.left.1 <;> simp [selectTail,PointCertificate.following,
      Selected.ofCertificate,h] <;> exact ih _

private theorem selectRecords_map {S T H} (L : List (PointCertificate S T H)) :
    selectRecords (L.map Selected.ofCertificate) = (PointCertificate.select L).1.map Selected.ofCertificate := by
  cases L with
  | nil => rfl
  | cons c L => simp [selectRecords,PointCertificate.select,selectTail_map]

def pack : List Point → List Point → List Point → List Selected
  | p::ps,l::ls,r::rs => ⟨p,l,r⟩::pack ps ls rs
  | _,_,_ => []

private theorem pack_map {S T H} (L : List (PointCertificate S T H)) :
    pack (L.map (fun c => c.origin)) (L.map (fun c => c.left)) (L.map (fun c => c.right)) =
    L.map Selected.ofCertificate := by induction L <;> simp_all [pack,Selected.ofCertificate]

/-- Initialize the selected records for the first side with no shortcuts. -/
def initializeSelected (A B : List Point) : Option (List Selected) × ℕ :=
  let (origins,classified) := candidatesInside A B
  let (left,leftWork) := initializeExits A B false
  let (right,rightWork) := initializeExits A B true
  (do
    let l ← left
    let r ← right
    return selectRecords (pack origins l r),
    classified+leftWork+rightWork+origins.length)

theorem initializeSelected_full {A B : List Point} (leg : (Inputs.mk A B).Legal) :
    let result := initializeSelected A B
    ∃ L : List (PointCertificate A.toFinset B.toFinset ∅),
      PointCertificate.Maximal L.toFinset ∧ result.1 = some (L.map Selected.ofCertificate) ∧
      result.2 ≤ 15*A.length+5*B.length ∧ L.Pairwise (fun p q => p.origin.1 < q.origin.1) ∧ L.length ≤ A.length := by
  let S := A.toFinset
  let T := B.toFinset
  let cs := PointCertificate.candidates S T ∅
  have left : A = UpperChain S := leg.1
  have outer : B = UpperChain T := leg.2
  have hs : A.Pairwise (fun p q => p.1 < q.1) := left ▸ upperChain_increasing S
  have hi := candidatesInside_spec A T (hs.imp (fun h => h.le))
  rw [←outer] at hi
  have pts : (candidatesInside A B).1 = cs.map (fun c => c.origin) := by
    rw [hi.1]
    change _ = ((UpperChain S).filterMap _).map _
    rw [←left]
    apply (origin_filter_aux A _).symm
    intro p hp
    exact mem_upperChain.mp (left ▸ hp)
  have len : (candidatesInside A B).1.length ≤ A.length := hi.1 ▸ List.length_filter_le ..
  have l := initializeExits_correct leg false
  have r := initializeExits_correct leg true
  have lval : (initializeExits A B false).1 = some (cs.map (fun c => c.left)) := l.1
  have rval : (initializeExits A B true).1 = some (cs.map (fun c => c.right)) := r.1
  have sub := (PointCertificate.select_spec cs PointCertificate.candidates_sorted).2.2.2
  refine ⟨(PointCertificate.select cs).1,(PointCertificate.select_maximal S T ∅).1,?_,?_,
    PointCertificate.candidates_sorted.sublist sub,sub.length_le.trans ?_⟩
  · simp [initializeSelected,lval,rval,pts,pack_map,selectRecords_map]
  · have := hi.2
    have := l.2
    have := r.2
    change (candidatesInside A B).2+(initializeExits A B false).2+
      (initializeExits A B true).2+(candidatesInside A B).1.length ≤ _
    omega
  · rw [left]
    exact List.length_filterMap_le ..

theorem initializeSelected_correct {A B : List Point} (leg : (Inputs.mk A B).Legal) :
    let result := initializeSelected A B
    ∃ L : List (PointCertificate A.toFinset B.toFinset ∅),
      PointCertificate.Maximal L.toFinset ∧ result.1 = some (L.map Selected.ofCertificate) ∧
      result.2 ≤ 15*A.length+5*B.length := by
  obtain ⟨cs,m,ok,cost,_,_⟩ := initializeSelected_full leg
  exact ⟨cs,m,ok,cost⟩

end DCH.Merger.Overlay
