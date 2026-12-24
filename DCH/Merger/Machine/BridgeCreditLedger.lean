module

public import DCH.Merger.Machine.BridgeNativeDepartures
public import DCH.Merger.Machine.BridgeRequestCost

/-! Settle actual bridge-search charges against the two sides of the
stable certificate potential, including point insertions and deletions. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set
open scoped Classical

def ownerCredit (K : Inputs) (g : Bool) (sel : Finset Point) (csp : ℕ) (q : Point) :=
  (phase (K.side g).toFinset (K.side (!g)).toFinset sel q).credit csp

def bridgePotential (K : Inputs) (sel : Finset Point) (csp : ℕ) :=
  certificatePotential K.left.toFinset K.right.toFinset sel sel csp

private theorem absent_credit {K g sel csp q} (out : q∉K.side g) : ownerCredit K g sel csp q=0 := by
  simp [ownerCredit,phase,out,Phase.credit]

private theorem capped_credit (K : Inputs) (g : Bool) (sel : Finset Point) (csp : ℕ) (q : Point) :
    ownerCredit K g sel csp q ≤ csp+3 := by
  unfold ownerCredit
  cases phase (K.side g).toFinset (K.side (!g)).toFinset sel q <;> simp [Phase.credit]

private theorem ledger_sum {K : Inputs} {D : Finset Point} (live : K.points⊆D) (sel : Finset Point) (csp : ℕ) :
    (∑ q∈D, (ownerCredit K false sel csp q+ownerCredit K true sel csp q))=bridgePotential K sel csp := by
  have side (g : Bool) : (∑ q∈D,ownerCredit K g sel csp q)=(∑ q∈(K.side g).toFinset,ownerCredit K g sel csp q) :=
    (Finset.sum_subset (fun p hp => live ((side_union K g ▸ Finset.mem_union_left _ hp))) (fun q _ h => absent_credit (fun m => h (List.mem_toFinset.mpr m)))).symm
  rw [Finset.sum_add_distrib,side false,side true]
  rfl

def PreservesSelections (I J : Inputs) (old new_ : Finset Point) :=
  ∀ g q, q∈I.side g → q∈J.side g → q∈old → q∈interior (upperClosure (J.side (!g)).toFinset) → q∈new_

variable {I : Inputs} {d : Bool} {pivot : Point} {fresh : List Point}
local notation "J" => I.replace d pivot fresh

theorem retained_credit {old new_ : Finset Point} (legal : LegalReplace I d pivot fresh) (keep : PreservesSelections I J old new_)
    (g : Bool) (csp : ℕ) {q : Point} (prior : q∉fresh) : ownerCredit J g new_ csp q ≤ ownerCredit I g old csp q := by
  by_cases present : q∈(J).side g
  · have before : q∈I.side g := by cases d <;> cases g <;> first | exact present | exact (splice_mem_source pivot fresh _ present).resolve_right prior
    have shrunk : upperClosure ((J).side (!g)).toFinset ⊆ upperClosure (I.side (!g)).toFinset := by
      cases d <;> cases g <;> first | exact Subset.rfl | exact legal.shrinking
    by_cases inside : q∈interior (upperClosure ((J).side (!g)).toFinset)
    · have was := interior_mono shrunk inside
      by_cases prev : q∈old
      · simp only [ownerCredit,phase,List.mem_toFinset,present,before,not_true_eq_false,↓reduceIte,inside,was,prev,keep g q before present prev inside,le_refl]
      · simp only [ownerCredit,phase,List.mem_toFinset,present,before,not_true_eq_false,↓reduceIte,inside,was,prev]
        split <;> simp [Phase.credit]
    · by_cases was : q∈interior (upperClosure (I.side (!g)).toFinset)
      · simp only [ownerCredit,phase,List.mem_toFinset,present,before,not_true_eq_false,↓reduceIte,inside,was]
        split_ifs <;> simp [Phase.credit]
      · by_cases visible : q∈upperVertices I.points
        · have after := upperVertex_persists legal.union_shrinks visible (side_union J g ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr present))
          simp only [ownerCredit,phase,List.mem_toFinset,present,before,not_true_eq_false,↓reduceIte,inside,was,side_union,visible,after,le_refl]
        · simp only [ownerCredit,phase,List.mem_toFinset,present,before,not_true_eq_false,↓reduceIte,inside,was,side_union,visible]
          split_ifs <;> simp [Phase.credit]
  · rw [absent_credit present];omega

/-- Each distinct nonfresh charge must decrease its own side's actual
phase credit. Fresh points pay the initial credit and at most one
departure. Previously deleted points and retired selections are included
in the settlement of the full old and new certificate potentials. -/
theorem settle_departures {old new_ : Finset Point} (legal : LegalReplace I d pivot fresh) (dis : exclusive J)
    (keep : PreservesSelections I J old new_) (csp : ℕ) (D : Finset Point)
    (pays : ∀ q∈D,q∈fresh ∨ ∃ g,departureCredit I J g old new_ csp q) :
    bridgePotential J new_ csp+D.card ≤ bridgePotential I old csp + fresh.length*(csp+4) := by
  let U := (I.points∪(J).points)∪(fresh.toFinset∪D)
  have oi : I.points⊆U := Finset.subset_union_left.trans Finset.subset_union_left
  have nj : (J).points⊆U := Finset.subset_union_right.trans Finset.subset_union_left
  have freshU : fresh.toFinset⊆U := Finset.subset_union_left.trans Finset.subset_union_right
  have depU : D⊆U := Finset.subset_union_right.trans Finset.subset_union_right
  have indicator (A : Finset Point) (inc : A⊆U) (k : ℕ) : (∑ q∈U,if q∈A then k else 0)=A.card*k := by
    rw [←Finset.sum_filter]
    have eq : U.filter (·∈A)=A := by ext q;simp only [Finset.mem_filter];exact and_iff_right_of_imp (fun m => inc m)
    simp [eq]
  have points (q : Point) (_ : q∈U) :
      ownerCredit J false new_ csp q+ownerCredit J true new_ csp q+(if q∈D then 1 else 0) ≤
      ownerCredit I false old csp q+ownerCredit I true old csp q+(if q∈fresh.toFinset then csp+4 else 0) := by
    by_cases born : q∈fresh
    · have budget : ownerCredit J false new_ csp q+ownerCredit J true new_ csp q≤csp+3 := by
        by_cases onLeft : q∈(J).side false
        · have absent : q∉(J).side true := fun m => Finset.disjoint_left.mp dis (List.mem_toFinset.mpr onLeft) (List.mem_toFinset.mpr m)
          simpa only [absent_credit absent,Nat.add_zero] using capped_credit J false new_ csp q
        · simpa only [absent_credit onLeft,Nat.zero_add] using capped_credit J true new_ csp q
      simp only [List.mem_toFinset,born,↓reduceIte];split <;> omega
    · have lf := retained_credit legal keep false csp born
      have rt := retained_credit legal keep true csp born
      simp only [List.mem_toFinset,born,↓reduceIte,Nat.add_zero]
      by_cases moved : q∈D
      · obtain ⟨g,pay⟩ := (pays q moved).resolve_left born
        change ownerCredit J g new_ csp q+1≤ownerCredit I g old csp q at pay
        cases g <;> simp only [moved,↓reduceIte] <;> omega
      · simp only [moved,↓reduceIte,Nat.add_zero];exact Nat.add_le_add lf rt
  have total := Finset.sum_le_sum points
  rw [Finset.sum_add_distrib,ledger_sum nj,indicator D depU,Nat.mul_one,
    Finset.sum_add_distrib,ledger_sum oi,indicator fresh.toFinset freshU] at total
  exact total.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (List.toFinset_card_le _)) _)

end DCH.Merger.Physical.BridgeCode
