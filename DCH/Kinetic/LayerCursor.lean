module

public import DCH.Kinetic.Occupied

/-! Read a representative's point, expiration and private address from its
slot, follow links to the requested time, and describe its replacement
fields. All inputs used by the scan are stored fields. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

open Tournament Rebuild Cslib.Algorithms.Lean

def Layer.scanSlot {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h) (u : ℝ)
    (i : Occupied s.secondary.records) : CursorScan P.Location :=
  let r := (s.secondary.records.get i.val).get i.property
  let n := (s.refs.get i.val).getD 0
  walkLocated P (s.blocks.get i.val) u (P.restore r.1 n) r.2

theorem Layer.scanSlot_ok {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h) (ok : s.OK P)
    (u : ℝ) (fwd : t ≤ u) (i : Occupied s.secondary.records) :
    let z := s.scanSlot P u i
    let a := s.answers P ok i
    let w := walk (P.prev (s.blocks.get i.val)) a u fwd
    P.resident (s.blocks.get i.val) z.loc ∧ (P.point z.loc,z.expires) = record w.answer ∧
      z.hops = w.arrivals.length ∧ z.time ≤ 4*z.hops+1 := by
  let r := (s.secondary.records.get i.val).get i.property
  have cur : s.secondary.records.get i.val = some r := (Option.some_get i.property).symm
  have token := ok.located i.val
  rw [cur] at token
  cases eq : s.refs.get i.val with
  | none => simp [eq,SlotCursor] at token
  | some n =>
    rw [eq] at token
    obtain ⟨resident,line⟩ := token
    let a := s.answers P ok i
    have data : record a = r := rfl
    have v : a.line = P.point (P.restore r.1 n) := (congrArg Prod.fst data).trans line.symm
    obtain ⟨r',e,hop,cost⟩ := walkLocated_correct P _ a _ resident v fwd
    change P.resident _ (s.scanSlot P u i).loc ∧ _
    have state : s.scanSlot P u i = walkLocated P (s.blocks.get i.val) u (P.restore r.1 n) a.expires := by
      simp [scanSlot,r,eq,a,Layer.answers,fromStored,fromRecord]
    rw [state]; exact ⟨r',e,hop,cost⟩

theorem forward_walk_eq {ι} {B : ι → Finset Point} {t u} (Q : Queue B t) (fwd : t ≤ u)
    (prev : ∀ i, ∀ p ∈ upperVertices (B i), Previous (B i) p) (i : ι) :
    ForwardAnswer Q fwd prev i = (walk (prev i) (Q.answers i) u fwd).answer := by
  unfold ForwardAnswer Queue.advance
  split
  next early => rw [walk,dite_eq_left early]
  next => rfl

end DCH.Kinetic
