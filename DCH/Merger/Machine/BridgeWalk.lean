module

public import DCH.Merger.Machine.BridgeMove

/-! The fixed bridge loop begins with facing cursors and ends with the
two contact shells in registers zero and one. All neighbor fetches,
pair-table probes, orientation tests, bounds checks and loop jumps are
charged in the native instruction trace. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

def dispatch : Code :=
  .branch (.equal 18 19) .skip <|
  .branch (.equal 18 6) (move false false) <|
  .branch (.equal 18 7) (move false true) <|
  .branch (.equal 18 8) (move true false) (move true true)

def iteration : Code := .seq test dispatch

def walk : Routine R F := .repeatWhile (.less 19 18) 5 (iteration.code 5)

structure Layout (e : ExecutedSearch) where
  l : Tape e.A false
  r : Tape e.B true
  lt : Tables l e.jumps
  rt : Tables r e.jumps

structure Layout.Rows {e : ExecutedSearch} (P : Layout e) (h : Storage) : Prop where
  left : P.l.Valid h
  right : P.r.Valid h
  ldir : ∀ f,Directory h (P.lt.arcs f)
  rdir : ∀ f,Directory h (P.rt.arcs f)

structure Layout.At {e : ExecutedSearch} (P : Layout e) (s : Mem) (w : SearchPosition) : Prop where
  common : Common s e.z
  left : Axis P.l P.lt s w.left
  right : Axis P.r P.rt s w.right

def dispatchValue (m : BridgeMove) : Code := match m.step with | none => .skip | some (b,f) => move b f

theorem dispatch_exec (s : Mem) (c : Common s z) (m : BridgeMove) (tag : s.reg 18=.scalar (action m)) :
    dispatch.exec s=(dispatchValue m).exec s := by
  cases m <;> norm_num [action,dispatch,Script.exec,Comparison.target,tag,c.zero,c.c1,c.c2,c.c3,dispatchValue,BridgeMove.step]

theorem Axis.untouched {t : Tape A (!side)} {tbl : Tables t j} {s u : Mem} {w f}
    (axis : Axis t tbl s w) (save : ∀ k : Reg, k.val<28 → k≠curReg side → k≠edgeReg side (!f) → u.reg k=s.reg k) :
    Axis t tbl u w := by
  refine ⟨(save _ ?_ ?_ ?_).trans axis.cursor,(save _ ?_ ?_ ?_).trans axis.gate,fun d => (save _ ?_ ?_ ?_).trans (axis.edge d),
    fun d => (save _ ?_ ?_ ?_).trans (axis.dirs d)⟩
  all_goals cases side <;> cases f <;> (try cases d) <;> decide

theorem Common.untouched {s u : Mem} {z side f} (c : Common s z)
    (save : ∀ k : Reg,k.val<28 → k≠curReg side → k≠edgeReg side (!f) → u.reg k=s.reg k) : Common u z := by
  refine ⟨(save _ ?_ ?_ ?_).trans c.div,(save _ ?_ ?_ ?_).trans c.nil_,(save _ ?_ ?_ ?_).trans c.c1,
    (save _ ?_ ?_ ?_).trans c.c2,(save _ ?_ ?_ ?_).trans c.c3,(save _ ?_ ?_ ?_).trans c.c4,(save _ ?_ ?_ ?_).trans c.zero⟩
  all_goals cases side <;> cases f <;> decide

theorem Layout.single {e : ExecutedSearch} (P : Layout e) {s : Mem} {w : SearchPosition}
    (rows : P.Rows s.heap) (at_ : P.At s w) (v : w.Valid e.A.length e.B.length e.gi e.gj) :
    let m := direction (e.A.node w.left.atIndex) (e.B.node w.right.atIndex) e.z
    let next := match m.step with | none => w | some (b,f) => w.move b f e.jumps
    ∃ u,iteration.exec s=some u ∧ u.heap=s.heap ∧ P.At u next ∧ u.reg 18=.scalar (action m) := by
  let m := direction (e.A.node w.left.atIndex) (e.B.node w.right.atIndex) e.z
  have li := v.1.2.trans_le v.2.2.1
  have ri := v.2.2.2.1.2.trans_le v.2.2.2.2.2
  have active : Active s (P.l.raw w.left.atIndex) (P.r.raw w.right.atIndex) P.l.fence P.r.fence e.z :=
    ⟨at_.left.cursor,at_.right.cursor,at_.left.gate,at_.right.gate,at_.common.div,at_.common.nil_,at_.common.zero⟩
  have VA := e.A.valid _ li
  have VB := e.B.valid _ ri
  have ord := (e.left _ (upperVertices_subset _ VA.vertex)).trans (e.right _ (upperVertices_subset _ VB.vertex))
  have first := test_result s _ _ _ _ _ active (rows.left _ li) (rows.right _ ri)
    ((P.l.model _ li) ▸ VA) ((P.r.model _ ri) ▸ VB) (by simpa only [P.l.model _ li,P.r.model _ ri] using ord)
  obtain ⟨t,eval,heap,kept,neigh,tag⟩ := first
  have sig : t.reg 18=.scalar (action m) := by simpa only [P.l.model _ li,P.r.model _ ri] using tag
  have keep (k : Reg) (h : persists k) : t.reg k=s.reg k := kept k (by rcases h with a|a;exact Or.inl a;right;omega)
    (by intro eq;subst k;rcases h with a|a <;> contradiction)
  have la := at_.left.frame keep
  have ra := at_.right.frame keep
  have co := at_.common.frame keep
  have run := dispatch_exec t co m sig
  have done_ (u : Mem) (ev : (dispatchValue m).exec t=some u) : iteration.exec s=some u := by
    simp only [iteration,Script.exec,eval,Option.bind_some,run,ev]
  have finish (side f : Bool) (step : m.step=some (side,f)) :
      ∃ u,iteration.exec s=some u ∧ u.heap=s.heap ∧ P.At u (w.move side f e.jumps) ∧ u.reg 18=.scalar (action m) := by
    have dir := search_step_towards e.A e.B e.left e.right e.goal v step
    have start : dispatchValue m=move side f := by simp [dispatchValue,step]
    cases side with
    | false =>
      have can : if f then w.left.atIndex+1<w.left.hi else w.left.lo<w.left.atIndex := by
        have ⟨a,b⟩ := v.2.1;cases f <;> simp_all <;> omega
      have nb : t.reg (adjReg false f)=.ptr (P.l.cell (if f then w.left.atIndex+1 else w.left.atIndex-1)).addr := by
        cases f with
        | false =>
          have p := P.l.prev _ li (by have h : w.left.lo<w.left.atIndex := can;omega)
          have read := neigh (2 : Fin 6)
          rw [show nodeReg 2=adjReg false false by decide] at read
          simpa [neighbors,p,Tape.cell] using read
        | true =>
          have p := P.l.next _ li ((show w.left.atIndex+1<w.left.hi from can).trans_le v.2.2.1)
          have read := neigh (3 : Fin 6)
          rw [show nodeReg 3=adjReg false true by decide] at read
          simpa [neighbors,p,Tape.cell] using read
      obtain ⟨u,ev,h,axis,save⟩ := move_exec la (heap ▸ rows.left) (heap ▸ rows.ldir f) co.nil_ v.1 v.2.2.1 can nb
      exact ⟨u,done_ u (start ▸ ev),h.trans heap,⟨co.untouched save,axis,Axis.untouched (side:=false) ra save⟩,
        (save 18 (by decide) (by decide) (by cases f <;> decide)).trans sig⟩
    | true =>
      have can : if f then w.right.atIndex+1<w.right.hi else w.right.lo<w.right.atIndex := by
        have ⟨a,b⟩ := v.2.2.2.2.1;cases f <;> simp_all <;> omega
      have nb : t.reg (adjReg true f)=.ptr (P.r.cell (if f then w.right.atIndex+1 else w.right.atIndex-1)).addr := by
        cases f with
        | false =>
          have p := P.r.prev _ ri (by have h : w.right.lo<w.right.atIndex := can;omega)
          have read := neigh (4 : Fin 6)
          rw [show nodeReg 4=adjReg true false by decide] at read
          simpa [neighbors,p,Tape.cell] using read
        | true =>
          have p := P.r.next _ ri ((show w.right.atIndex+1<w.right.hi from can).trans_le v.2.2.2.2.2)
          have read := neigh (5 : Fin 6)
          rw [show nodeReg 5=adjReg true true by decide] at read
          simpa [neighbors,p,Tape.cell] using read
      obtain ⟨u,ev,h,axis,save⟩ := move_exec ra (heap ▸ rows.right) (heap ▸ rows.rdir f) co.nil_ v.2.2.2.1 v.2.2.2.2.2 can nb
      exact ⟨u,done_ u (start ▸ ev),h.trans heap,⟨co.untouched save,Axis.untouched (side:=true) la save,axis⟩,
        (save 18 (by decide) (by decide) (by cases f <;> decide)).trans sig⟩
  change ∃ u,iteration.exec s=some u ∧ u.heap=s.heap ∧ P.At u (match m.step with | none => w | some (b,f) => _) ∧ _
  cases st : m.step with
  | none => exact ⟨t,done_ t (by simp [dispatchValue,st,Script.exec]),heap,⟨co,la,ra⟩,sig⟩
  | some pair => exact finish pair.1 pair.2 st

end DCH.Merger.Physical.BridgeCode
