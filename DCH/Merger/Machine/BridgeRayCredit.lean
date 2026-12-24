module

public import DCH.Merger.Machine.BridgeCreditLedger
public import DCH.Merger.Machine.BridgeRayInstall

/-! A source endpoint moves monotonically inward as that source shrinks.
Each opposite input crossed by its retained ray finger spends one of
the two directional credits of that input. Credits for both directions
are initialized in linear space and replenished only for fresh inputs. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay Set
open scoped Classical

def axis (left : Bool) (q : Point) := if left then q.1 else -q.1
def reachable (S : Finset Point) (left : Bool) (q : Point) := ∃ t∈S,axis left t≤axis left q

def credits (I : Inputs) (g left : Bool) :=
  (I.side g).toFinset.filter (reachable (I.side (!g)).toFinset left)

theorem credit_bound (I : Inputs) (g left : Bool) : (credits I g left).card≤(I.side g).length :=
  (Finset.card_le_card (Finset.filter_subset ..)).trans (List.toFinset_card_le _)

theorem reachable_shrinks {A B : Finset Point} (shrink : upperClosure B⊆upperClosure A) {left q}
    (new_ : reachable B left q) : reachable A left q := by
  obtain ⟨x,m,le⟩ := new_
  obtain ⟨⟨p,pm,pl⟩,r,rm,rl⟩ := (closure_iff_roof.mp (shrink (subset_upperClosure B m))).1
  cases left
  · exact ⟨r,upperVertices_subset _ (mem_upperChain.mp rm),(neg_le_neg rl).trans le⟩
  · exact ⟨p,upperVertices_subset _ (mem_upperChain.mp pm),pl.trans le⟩

variable {I : Inputs} {d : Bool} {p : Point} {fresh : List Point}
local notation "J" => I.replace d p fresh

theorem created_credits (legal : LegalReplace I d p fresh) (g dir : Bool) :
    credits J g dir \ credits I g dir ⊆ if g=d then fresh.toFinset else ∅ := by
  intro q m
  obtain ⟨new_,old⟩ := Finset.mem_sdiff.mp m
  obtain ⟨inJ,reach⟩ := Finset.mem_filter.mp new_
  have shrink : upperClosure ((J).side (!g)).toFinset⊆upperClosure (I.side (!g)).toFinset := by
    cases g <;> cases d <;> first | exact Subset.rfl | exact legal.shrinking
  have gone : q∉I.side g := fun before => old (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr before,reachable_shrinks shrink reach⟩)
  have inNew := List.mem_toFinset.mp inJ
  by_cases eq : g=d
  · rw [ite_eq_left eq];apply List.mem_toFinset.mpr
    rw [eq] at gone inNew
    cases d <;> exact (splice_mem_source p fresh _ inNew).resolve_left gone
  · have same : (J).side g=I.side g := by cases g <;> cases d <;> simp_all [Inputs.side,Inputs.replace,Inputs.write]
    exact (gone (same ▸ inNew)).elim

/-- The potential inequalities for one directional finger. -/
theorem settle (legal : LegalReplace I d p fresh) (g left : Bool) (D : Finset Point)
    (paid : D⊆credits I g left \ credits J g left) :
    D.card+(credits J g left).card ≤ (credits I g left).card+(if g=d then fresh.length else 0) := by
  have moves := Finset.card_le_card paid
  have add := Finset.card_le_card (created_credits legal g left)
  have old := Finset.card_sdiff_add_card_inter (credits I g left) (credits J g left)
  have new_ := Finset.card_sdiff_add_card_inter (credits J g left) (credits I g left)
  rw [Finset.inter_comm (credits J g left)] at new_
  by_cases eq : g=d
  · simp only [ite_eq_left eq] at add ⊢
    have := List.toFinset_card_le fresh
    omega
  · simp only [ite_eq_right eq,Finset.card_empty] at add ⊢
    omega

theorem crossed_credit {g left old new_ q} (oldTip : old∈(I.side (!g)).toFinset)
    (newTip : endpoint (UpperChain ((J).side (!g)).toFinset) left=some new_)
    (member : q∈(I.side g).toFinset) (passed : axis left old≤axis left q) (past : axis left q<axis left new_) :
    q∈credits I g left \ credits J g left := by
  have end_ := ((endpoint_spec ..).mp newTip).2
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨member,old,oldTip,passed⟩,?_⟩
  intro m
  obtain ⟨t,mt,le⟩ := (Finset.mem_filter.mp m).2
  have min : axis left new_≤axis left t := by cases left;exact neg_le_neg (end_ _ mt);exact end_ _ mt
  exact past.not_ge (min.trans le)

/-- Suffix starting at the retained predecessor in sweep order. At an
external column it starts at the first or last shell as appropriate. -/
def frontier (left : Bool) (x : ℝ) : List Cell→List Cell
  | [] => []
  | [a] => [a]
  | a::b::bs => if x<axis left b.point then a::b::bs else frontier left x (b::bs)

def crossed (left : Bool) (x : ℝ) : List Cell→List Cell
  | [] | [_] => []
  | _::b::bs => if x<axis left b.point then [] else b::crossed left x (b::bs)

theorem frontier_sublist (left : Bool) (x : ℝ) (xs : List Cell) : (frontier left x xs).Sublist xs := by
  match xs with
  | [] | [_] => exact List.Sublist.refl _
  | a::b::bs =>
    rw [frontier];split
    · exact List.Sublist.refl _
    · exact (frontier_sublist left x (b::bs)).cons a
termination_by xs.length

theorem frontier_later {left : Bool} {xs : List Cell} (ord : xs.Pairwise (fun a b => axis left a.point<axis left b.point))
    (x : ℝ) : ∀ q∈(frontier left x xs).tail,x<axis left q.point := by
  match xs with
  | [] | [_] => simp [frontier]
  | a::b::bs =>
    rw [frontier];split
    next lt => intro q m;rcases List.mem_cons.mp m with rfl|m;exact lt;exact lt.trans ((List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).1 q m)
    next => exact frontier_later (List.pairwise_cons.mp ord).2 x
termination_by xs.length

theorem crossed_tail (left : Bool) (x : ℝ) (xs : List Cell) : (crossed left x xs).Sublist xs.tail := by
  match xs with
  | [] | [_] => exact .slnil
  | a::b::bs =>
    rw [crossed];split
    · exact List.nil_sublist _
    · exact (crossed_tail left x (b::bs)).cons_cons b
termination_by xs.length

theorem crossed_before (left : Bool) (x : ℝ) (xs : List Cell) : ∀ c∈crossed left x xs,axis left c.point≤x := by
  match xs with
  | [] | [_] => simp [crossed]
  | _::b::bs =>
    rw [crossed];split
    next => simp
    next not_ => intro c m;rcases List.mem_cons.mp m with rfl|m;exact le_of_not_gt not_;exact crossed_before left x (b::bs) c m
termination_by xs.length

theorem visits_crossed (x : ℝ) (a : Cell) (as : List Cell) : visits x (a::as)=(crossed true x (a::as)).length+1 := by
  induction as generalizing a with
  | nil => rfl
  | cons b bs ih =>
    by_cases early : x<b.point.1 <;> simp [visits,crossed,axis,early,ih,Nat.add_comm]

/-- Every distinct actual advance from the old oriented cursor is paid.
The disjoint-column premise is supplied by general position of the new
inputs. No term counts the length of an unchanged opposing chain. -/
theorem advance_budget (legal : LegalReplace I d p fresh) (g left : Bool) (xs : List Cell)
    (points : ∀ c∈xs,c.point∈(I.side g).toFinset) (order : xs.Pairwise (fun a b => axis left a.point<axis left b.point))
    (old new_ : Point) (oldTip : old∈(I.side (!g)).toFinset)
    (future : endpoint (UpperChain ((J).side (!g)).toFinset) left=some new_)
    (split : ∀ c∈xs,c.point.1≠new_.1) :
    let shifts := crossed left (axis left new_) (frontier left (axis left old) xs)
    shifts.length+(credits J g left).card ≤ (credits I g left).card+(if g=d then fresh.length else 0) := by
  let initial := frontier left (axis left old) xs
  let shifts := crossed left (axis left new_) initial
  have sub := crossed_tail left (axis left new_) initial
  have all_ : initial.Sublist xs := frontier_sublist ..
  have visits : shifts.Sublist xs := (sub.trans (List.tail_sublist initial)).trans all_
  have nd : (shifts.map Cell.point).Nodup := by
    apply ((List.pairwise_map (R:=fun a b : Point => axis left a<axis left b)).mpr (order.sublist visits)).imp
    exact fun lt eq => lt.ne (congrArg (axis left) eq)
  have bound := settle legal g left (shifts.map Cell.point).toFinset (by
    intro q member
    obtain ⟨c,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    have mem := visits.subset m
    have high := crossed_before left (axis left new_) initial _ m
    have diff : axis left c.point≠axis left new_ := by cases left <;> simpa [axis] using split c mem
    exact crossed_credit oldTip future (points _ mem) (frontier_later order _ _ (sub.subset m)).le (lt_of_le_of_ne high diff))
  simpa only [List.toFinset_card_of_nodup nd,List.length_map] using bound

end DCH.Merger.Physical.BridgeCode.RayScan
