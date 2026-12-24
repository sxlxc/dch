module

public import DCH.IntervalTree.CatalogReports

/-! Identical named exterior chunks have identical activity reports,
including the two chunks next to the edited interval. The adjoining
point inside the interval is preserved wherever an exterior exists. -/

@[expose] public section
noncomputable section

namespace DCH.Parametric.Outer.Catalog
open Kinetic ChainTree IntervalTree IntervalTree.Maintenance

def reports (left right : Option Point) (cs : List Piece) := (describe left right (cs.map Piece.points)).ret

theorem reports_cons (left right : Option Point) (a : Piece) (as : List Piece) :
    reports left right (a::as) =
      let next := (as.head?.map Piece.first).or right
      ⟨⟨a.points,lowerEnd a.last next,upperEnd a.first left⟩,(arcStream left next a.points).ret⟩ ::
        reports (some a.last) right as := by
  have last : a.points.getLastD a.first = a.last := by
    rw [List.getLastD_eq_getLast?]; simp [a.endpoint,Piece.points]
  have next : (as.map Piece.points).head?.bind List.head? = as.head?.map Piece.first := by cases as <;> rfl
  change ⟨⟨a.points,lowerEnd (a.points.getLastD a.first) _,_⟩,(arcStream _ _ a.points).ret⟩::
    reports (some (a.points.getLastD a.first)) right as = _
  rw [last,next]

theorem reports_append (left right : Option Point) (a b : List Piece) :
    reports left right (a++b) = reports left (((b.flatMap Piece.points).head?).or right) a ++
      reports (((a.flatMap Piece.points).getLast?).or left) right b := by
  induction a generalizing left with
  | nil => rfl
  | cons p ps ih =>
    rw [List.cons_append,reports_cons,reports_cons,ih]
    have tail : (p.points++ps.flatMap Piece.points).getLast? =
        (ps.flatMap Piece.points).getLast?.or (some p.last) := by
      rw [List.getLast?_append,show p.points.getLast?=some p.last from p.endpoint]
    simp only [List.flatMap_cons,tail,List.cons_append,points_first,List.head?_append,Option.map_or]
    cases ps <;> simp [List.flatMap_cons,points_last]

theorem exterior_reports (tree : Tree) (S : Finset Point) (h base : ℕ) (pos : 0<h) (rep : Represents tree S h)
    (p : Point) (seen : p ∈ UpperChain S) (fresh : List Point) (exposed : fresh=JoinDelete.newlyVisible S (S.erase p)) :
    let z := (update tree base h p fresh).ret
    ∃ (L R : List Piece) (outsideL outsideR : List Payload),
      sequence tree=L++z.retired++R ∧ sequence z.tree=L++z.born++R ∧
      reports none none (sequence tree) = outsideL++reports z.left z.right z.retired++outsideR ∧
      reports none none (sequence z.tree) = outsideL++reports z.left z.right z.born++outsideR ∧
      outsideL.length=L.length ∧ outsideR.length=R.length := by
  let z := (update tree base h p fresh).ret
  obtain ⟨_,⟨L,R,before,after,left,right,edgeL,edgeR⟩,_⟩ := update_complete tree S h base pos rep p seen fresh exposed
  change sequence tree = L++z.retired++R at before
  change sequence z.tree = L++z.born++R at after
  change z.left=_ at left; change z.right=_ at right
  change L ≠ [] → (z.born.flatMap Piece.points).head? = (z.retired.flatMap Piece.points).head? at edgeL
  change R ≠ [] → (z.born.flatMap Piece.points).getLast? = (z.retired.flatMap Piece.points).getLast? at edgeR
  let leftReports (cs : List Piece) := reports none (((cs++R).flatMap Piece.points).head?) L
  let rightReports (cs : List Piece) := reports (((L++cs).flatMap Piece.points).getLast?) none R
  have split (cs : List Piece) : reports none none (L++cs++R) =
      leftReports cs++reports z.left z.right cs++rightReports cs := by
    rw [reports_append none none (L++cs) R,reports_append none _ L cs]
    simp only [left,right,Option.or_none,List.flatMap_append,List.head?_append,leftReports,rightReports]
  have leftEq : leftReports z.born=leftReports z.retired := by
    by_cases nil : L=[]
    · simp [leftReports,nil,reports,describe]
    · simp only [leftReports,List.flatMap_append,List.head?_append,edgeL nil]
  have rightEq : rightReports z.born=rightReports z.retired := by
    by_cases nil : R=[]
    · simp [rightReports,nil,reports,describe]
    · simp only [rightReports,List.flatMap_append,List.getLast?_append,edgeR nil]
  have lengths (xs : List Piece) (l r : Option Point) : (reports l r xs).length = xs.length := by
    induction xs generalizing l with
    | nil => rfl
    | cons p ps ih => simp only [reports_cons,List.length_cons,ih]
  exact ⟨L,R,leftReports z.retired,rightReports z.retired,before,after,
    before ▸ split _,by rw [after,split,leftEq,rightEq],lengths ..,lengths ..⟩

end DCH.Parametric.Outer.Catalog
