module

public import DCH.Merger.Machine.BridgeRaySplice

/-! Identify the unique open supporting edge of a vertical endpoint
from the two shells adjacent to its persistent finger, in either
source-thread direction. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice CertificateDifference Overlay
open scoped Classical

def nearPair (left : Bool) (x : ℝ) : List Cell → Option (Cell×Cell)
  | a::b::_ =>
    let e := if left then (a,b) else (b,a)
    if e.1.point.1<x ∧ x<e.2.point.1 then some e else none
  | _ => none

private theorem bracket_at {x : ℝ} (pre : List Cell) (a b : Cell) (bs : List Cell)
    (order : (pre++a::b::bs).Pairwise (fun p q => p.point.1<q.point.1)) (lo : a.point.1<x) (hi : x<b.point.1) :
    bracket x (pre++a::b::bs)=some (a,b) := by
  induction pre with
  | nil => simp [bracket,lo,hi]
  | cons c cs ih =>
    have tail := (List.pairwise_cons.mp order).2
    rw [←ih tail]
    cases cs with
    | nil => simp [bracket,not_lt.mpr lo.le]
    | cons q qs =>
      have low := (List.pairwise_cons.mp tail).1 a (by simp)
      change bracket x (c::q::(qs++a::b::bs))=bracket x (q::(qs++a::b::bs))
      rw [bracket,ite_eq_right (not_lt.mpr (low.trans lo).le)]

private theorem chosen {xs : List Cell} {left : Bool} {x : ℝ} {a b : Cell}
    (order : xs.Pairwise (fun p q => axis left p.point<axis left q.point))
    (pre bs : List Cell) (cut : xs=pre++a::b::bs) (lo : axis left a.point≤x) (hi : x<axis left b.point) :
    frontier left x xs=a::b::bs := by
  subst xs;rw [frontier_skip_prefix left x pre a (b::bs) order lo,frontier,ite_eq_left hi]

theorem cached_edge (left : Bool) (x : ℝ) (xs : List Cell)
    (order : xs.Pairwise (fun p q => p.point.1<q.point.1)) :
    nearPair left x (frontier left (if left then x else -x) (oriented left xs))=bracket x xs := by
  let key := if left then x else -x
  let front := frontier left key (oriented left xs)
  have o : (oriented left xs).Pairwise (fun p q => axis left p.point<axis left q.point) := by
    cases left;simpa only [oriented,Bool.false_eq_true,ite_false,List.pairwise_reverse,axis,neg_lt_neg_iff] using order;exact order
  have map (a b : Cell) : nearPair left x front=some (a,b) ↔ bracket x xs=some (a,b) := by
    constructor
    · intro m
      obtain ⟨pre,cut⟩ := frontier_suffix left key (oriented left xs)
      change pre++front=oriented left xs at cut
      match ef : front with
      | [] | [_] => simp [nearPair] at m
      | u::v::vs =>
        cases left
        · simp only [nearPair,Bool.false_eq_true,ite_false] at m
          split at m
          next h =>
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj m)
            have reverse_ := congrArg List.reverse cut
            have actual : xs=vs.reverse++v::u::pre.reverse := by simpa [oriented,List.append_assoc] using reverse_.symm
            rw [actual];exact bracket_at _ _ _ _ (actual ▸ order) h.1 h.2
          next => contradiction
        · simp only [nearPair,ite_true] at m
          split at m
          next h =>
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj m)
            change _=xs at cut;rw [←cut];exact bracket_at _ _ _ _ (cut ▸ order) h.1 h.2
          next => contradiction
    · intro m
      obtain ⟨⟨pre,tail,cut,to_⟩,lo,hi⟩ := bracket_sound xs x m
      cases tail with
      | nil =>
        change a=b at to_;subst b;exact (lo.asymm hi).elim
      | cons c cs =>
        change c=b at to_;subst c
        cases left
        · have rev : oriented false xs=cs.reverse++b::a::pre.reverse := by simp [cut,oriented,List.append_assoc]
          have h := chosen o cs.reverse pre.reverse rev (show axis false b.point≤ -x from neg_le_neg hi.le) (show -x<axis false a.point from neg_lt_neg lo)
          change nearPair false x (frontier false (-x) (oriented false xs))=_
          rw [h];simp [nearPair,lo,hi]
        · have h := chosen o pre cs cut (show axis true a.point≤x from lo.le) hi
          change nearPair true x (frontier true x (oriented true xs))=_
          rw [h];simp [nearPair,lo,hi]
  change nearPair left x front=_
  cases lhs : nearPair left x front with
  | none =>
    cases rhs : bracket x xs with
    | none => rfl
    | some ab => have bad := (map ab.1 ab.2).mpr rhs;rw [lhs] at bad;contradiction
  | some ab => exact ((map ab.1 ab.2).mp lhs).symm

end DCH.Merger.Physical.BridgeCode.RayScan
