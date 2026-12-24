module

public import DCH.Merger.ReestablishReverseOrigins
public import DCH.Merger.ReestablishFrame

/-! The linked sequence of ordinary search handles of a forward archive.
Retyping the end certificates preserves the endpoints and saved state of
each of its cells. Reverse spans belong to the other thread. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay
variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
  {p q z : SiteEnd S V G}

def Cell.save : Cell table p q → List SearchSlot → List SearchSlot
  | .forward a b arc .., t => (a.point,b.point,numericToken arc.saved,signal a,signal b)::t
  | .reverse .., t => t

def Sites.slots {p q : SiteEnd S V G} : Sites table p q → List SearchSlot
  | .done _ => []
  | .step c s => c.save s.slots

theorem Sites.slots_append (s : Sites table p q) (t : Sites table q z) :
    (s.append t).slots=s.slots++t.slots := by
  induction s with
  | done => rfl
  | step c tail ih =>
    rw [append,slots,ih]
    cases c <;> rfl

theorem Sites.slots_le (s : Sites table p q) : s.slots.length≤s.records.length := by
  induction s with
  | done => exact Nat.zero_le _
  | step c tail ih =>
    rw [records,List.length_cons,slots]
    cases c with
    | forward => exact Nat.succ_le_succ ih
    | reverse => exact Nat.le_succ_of_le ih

theorem retype_save {v : SpliceView} (edit : v.Valid V T) (shrunk : upperClosure T⊆upperClosure V)
    (hp : StableEnd v p) (hq : StableEnd v q) (c : Cell table p q)
    (model : RoofSite S T (discretize T G) G p.point.1 q.point.1) (t : List SearchSlot) :
    (retypeCell edit shrunk hp hq c model).save t=c.save t := by
  cases c with
  | forward => cases p <;> cases q <;> rfl
  | reverse => rfl

end DCH.Merger.Historical
