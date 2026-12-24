module

public import DCH.Merger.Machine.BridgeFiniteArchiveQueue
public import DCH.Merger.Machine.BridgeRayTableCall

/-! Detect disappearing ray equalities from the saved and current four-slot
directories. A ray can change issuing side while keeping its identity. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay RepairBatch
open scoped Classical

/-- The addresses stored by registration recognize exactly the surviving ray tags. -/
theorem ray_survives {I J : Inputs} {old now : Ray → Option RayRow}
    (earlier : Correct I old) (ok : J.Legal) (gp : GeneralPosition J.points)
    (dis : exclusive J) (current : Correct J now)
    (kept : ∀i, ∀e∈now i, ∀a∈choose e.point (old (false,i.2)) (old (true,i.2)), e=a)
    (fresh_ : ∀i, ∀e∈now i, choose e.point (old (false,i.2)) (old (true,i.2))=none →
      ∀g, ∀a∈old (g,i.2), e.addr≠a.addr)
    (unique : ∀i j, ∀a∈old i, ∀b∈old j, a.addr=b.addr → a.point=b.point)
    (i : Ray) {a : RayRow} (ma : a∈old i) :
    directed i.2 a∈J.eventSet ↔ ∃g, ∃e∈now (g,i.2), e.addr=a.addr := by
  obtain ⟨side,dir⟩ := i
  constructor
  · intro hit
    obtain ⟨g,found_⟩ := (issued_iff ok gp dis dir a).mp hit
    obtain ⟨e,me,tag⟩ := Option.map_eq_some_iff.mp ((current (g,dir)).trans found_)
    have point : e.point=a.point := congrArg Tagged.point tag
    have present : (choose e.point (old (false,dir)) (old (true,dir))).isSome := by
      apply choose_exists.mpr
      cases side
      · exact .inl ⟨a,ma,point.symm⟩
      · exact .inr ⟨a,ma,point.symm⟩
    obtain ⟨b,mb⟩ := Option.isSome_iff_exists.mp present
    have eq := kept (g,dir) e me b mb
    obtain ⟨bp,inOld⟩ := choose_member mb
    have same (s : Bool) (ms : b∈old (s,dir)) : b=a := by
      have bt : (old (s,dir)).map (directed dir)=some (directed dir a) := by
        simp [show old (s,dir)=some b from ms,directed,bp,point]
      have at_ : (old (side,dir)).map (directed dir)=some (directed dir a) := by
        rw [show old (side,dir)=some a from ma];rfl
      have slots := ray_tag_unique earlier bt at_
      exact Option.some.inj ((show old (s,dir)=some b from ms).symm.trans (slots ▸ ma))
    have ba := inOld.elim (same false) (same true)
    exact ⟨g,e,me,congrArg RayRow.addr (eq.trans ba)⟩
  · rintro ⟨g,e,me,id_⟩
    cases sel : choose e.point (old (false,dir)) (old (true,dir)) with
    | none => exact (fresh_ (g,dir) e me sel side a ma id_).elim
    | some b =>
      have eq := kept (g,dir) e me b sel
      obtain ⟨bp,m⟩ := choose_member sel
      have point := m.elim (fun mb => unique (false,dir) (side,dir) b mb a ma (eq ▸ id_))
        (fun mb => unique (true,dir) (side,dir) b mb a ma (eq ▸ id_))
      apply (issued_iff ok gp dis dir a).mpr
      refine ⟨g,(current (g,dir)).symm.trans ?_⟩
      simp [show now (g,dir)=some e from me,directed,bp.symm.trans point]

/-- Registration preserves separation of all four identities. If two
opposite rays are born at the same coordinate, their probes allocate
separate records. If an old ray changes sides, its new slot keeps its
original identity. -/
theorem registered_apart {J : Inputs} (old now : Ray→Option RayRow) (current : Correct J now)
    (earlier : ∀i j,i≠j → ∀a∈old i,∀b∈old j,a.addr≠b.addr)
    (reuse : ∀i,∀e∈now i,∀a∈choose e.point (old (false,i.2)) (old (true,i.2)),e=a)
    (new_ : ∀i,∀e∈now i,choose e.point (old (false,i.2)) (old (true,i.2))=none →
      ∀j,∀b∈old j,e.addr≠b.addr)
    (allocated : FreshApart allRays old now) :
    ∀i j,i≠j → ∀e∈now i,∀a∈now j,e.addr≠a.addr := by
  have has (i : Ray) : i∈allRays := by rcases i with ⟨g,d⟩;cases g <;> cases d <;> decide
  have source (i : Ray) (e : RayRow) (m : e∈now i) {a : RayRow}
      (sel : a∈choose e.point (old (false,i.2)) (old (true,i.2))) :
      ∃g,e∈old (g,i.2) := by
    have eq := reuse i e m a sel
    exact (choose_member sel).2.elim (fun b => ⟨false,eq ▸ b⟩) (fun b => ⟨true,eq ▸ b⟩)
  intro i j apart e me a ma eq
  cases one : choose e.point (old (false,i.2)) (old (true,i.2)) with
  | none =>
    cases two : choose a.point (old (false,j.2)) (old (true,j.2)) with
    | none => exact allocated i (has i) j (has j) apart e me a ma one two eq
    | some b =>
      obtain ⟨g,mb⟩ := source j a ma two
      exact new_ i e me one (g,j.2) a mb eq
  | some b =>
    obtain ⟨g,mg⟩ := source i e me one
    cases two : choose a.point (old (false,j.2)) (old (true,j.2)) with
    | none => exact new_ j a ma two (g,i.2) e mg eq.symm
    | some c =>
      obtain ⟨k,mk⟩ := source j a ma two
      have slots : (g,i.2)=(k,j.2) := by
        by_contra ne
        exact earlier _ _ ne e mg a mk eq
      have equal : e=a := Option.some.inj ((show old (g,i.2)=some e from mg).symm.trans (slots ▸ mk))
      have pol : i.2=j.2 := (Prod.mk.inj slots).2
      apply apart (ray_tag_unique current (z:=directed j.2 a) ?_ ?_)
      · rw [show now i=some e from me,equal,pol];rfl
      · rw [show now j=some a from ma];rfl

end DCH.Merger.Physical.BridgeCode.RayScan
