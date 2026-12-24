module

public import DCH.Merger.Machine.BridgeWindow

/-! A single native bridge-search move. The selected bypass or incident
neighbor replaces the cursor and the rejected portion of its window is
removed by installing the incident neighbor as its new inclusive bound. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

def curReg (side : Bool) : Reg := if side then 1 else 0
def gateReg (side : Bool) : Reg := if side then 3 else 2
def edgeReg (side high : Bool) : Reg :=
  if side then (if high then 23 else 22) else (if high then 21 else 20)
def adjReg (side forward : Bool) : Reg :=
  if side then (if forward then 15 else 14) else (if forward then 13 else 12)
def headReg (side forward : Bool) : Reg :=
  if side then (if forward then 27 else 26) else (if forward then 25 else 24)

structure Axis {S : Finset Point} {A : SearchChain S} {side : Bool} {j : Bypasses}
    (t : Tape A side) (tbl : Tables t j) (s : Mem) (w : Window) : Prop where
  cursor : s.reg (curReg side)=.ptr (t.cell w.atIndex).addr
  gate : s.reg (gateReg side)=t.fence
  edge : ∀ h,s.reg (edgeReg side h)=.ptr (t.cell (if h then w.hi-1 else w.lo)).addr
  dirs : ∀ f,s.reg (headReg side f)=firstArc (tbl.arcs f)

structure Common (s : Mem) (z : ℝ) : Prop where
  div : s.reg 4=.scalar (2*z)
  nil_ : s.reg 5=.nil
  c1 : s.reg 6=.scalar 1
  c2 : s.reg 7=.scalar 2
  c3 : s.reg 8=.scalar 3
  c4 : s.reg 9=.scalar 4
  zero : s.reg 19=.scalar 0

abbrev persists (k : Reg) : Prop := (k.val<10) ∨ (19 ≤ k.val ∧ k.val<28)

theorem Axis.frame {t : Tape A side} {tbl : Tables t j} {s u : Mem} {w}
    (h : Axis t tbl s w) (eq : ∀ k,persists k → u.reg k=s.reg k) : Axis t tbl u w := by
  refine ⟨(eq _ ?_).trans h.cursor,(eq _ ?_).trans h.gate,fun f => (eq _ ?_).trans (h.edge f),fun f => (eq _ ?_).trans (h.dirs f)⟩
  all_goals cases side <;> (try cases f) <;> decide

theorem Common.frame {s u : Mem} {z} (c : Common s z) (eq : ∀ k,persists k → u.reg k=s.reg k) : Common u z :=
  ⟨(eq _ (by decide)).trans c.div,(eq _ (by decide)).trans c.nil_,(eq _ (by decide)).trans c.c1,
   (eq _ (by decide)).trans c.c2,(eq _ (by decide)).trans c.c3,(eq _ (by decide)).trans c.c4,(eq _ (by decide)).trans c.zero⟩

def move (side f : Bool) : Code :=
  .seq (lookupDir (curReg side) (headReg side f)) <|
  .seq (select f (adjReg side f) (edgeReg side f)) <|
  .seq (assign (.copy (adjReg side f) (edgeReg side (!f)))) (assign (.copy 29 (curReg side)))

theorem move_exec {S : Finset Point} {A : SearchChain S} {j : Bypasses} {side f : Bool}
    {t : Tape A side} {tbl : Tables t j} {s : Mem} {w : Window}
    (axis : Axis t tbl s w) (valid : t.Valid s.heap) (dir : Directory s.heap (tbl.arcs f))
    (nil_ : s.reg 5=.nil) (hi : w.Inside w.atIndex) (cap : w.hi≤A.length)
    (can : if f then w.atIndex+1<w.hi else w.lo<w.atIndex)
    (adj : s.reg (adjReg side f)=.ptr (t.cell (if f then w.atIndex+1 else w.atIndex-1)).addr) :
    let v := w.move f (j side w.atIndex f)
    ∃ u,(move side f).exec s=some u ∧ u.heap=s.heap ∧ Axis t tbl u v ∧
      ∀ k,k.val<28 → k≠curReg side → k≠edgeReg side (!f) → u.reg k=s.reg k := by
  let i := w.atIndex
  have h := hi.2.trans_le cap
  have inside : (if f then w.hi-1 else w.lo) < A.length := by
    have a := hi.1;have b := hi.2;cases f <;> simp <;> omega
  obtain ⟨u,seek,uh,hit,keep⟩ := lookupDir_exec dir (tbl.fits f) axis.cursor (by cases side <;> decide)
    (by cases side <;> decide) nil_ (axis.dirs f)
  have small (k : Reg) (lt : k.val<28) : u.reg k=s.reg k := keep k (by intro e;subst k;contradiction) (by intro e;subst k;contradiction)
  have nv := (small (adjReg side f) (by cases side <;> cases f <;> decide)).trans adj
  have bv := (small (edgeReg side f) (by cases side <;> cases f <;> decide)).trans (axis.edge f)
  have ev : ∀ p∈targetCell (t.cell w.atIndex).addr (tbl.arcs f),HasPayload u.heap p :=
    fun _ hp => uh ▸ dir.target_cell hp
  obtain ⟨m,choose,mh,target,frame⟩ := select_exec (f:=f) (by cases side <;> cases f <;> decide : adjReg side f≠30)
    (by cases side <;> cases f <;> decide) (by cases side <;> cases f <;> decide : edgeReg side f≠30)
    nv bv ((small 5 (by decide)).trans nil_) (hit.trans (target_word ..)) (uh ▸ (valid _ inside).own) ev
  have same (k : Reg) (lt : k.val<28) : m.reg k=s.reg k :=
    (frame k (by intro e;subst k;contradiction) (by intro e;subst k;contradiction) (by intro e;subst k;contradiction)).trans (small k lt)
  let v := w.move f (j side w.atIndex f)
  have goal : m.reg 29=.ptr (t.cell v.atIndex).addr := by rw [target,tbl.raw_selected _ f _ h _ inside,selected_index t tbl w f hi cap can]
  let mid := m.put (edgeReg side (!f)) (m.reg (adjReg side f))
  let out := mid.put (curReg side) (mid.reg 29)
  have cur : out.reg (curReg side)=.ptr (t.cell v.atIndex).addr := by
    have r : mid.reg 29=m.reg 29 := Function.update_of_ne (by cases side <;> cases f <;> decide) ..
    simpa only [out,Store.put,Function.update_self,r] using goal
  have rest (k : Reg) (lt : k.val<28) (nc : k≠curReg side) (nb : k≠edgeReg side (!f)) :
      out.reg k=s.reg k := (Function.update_of_ne nc ..).trans ((Function.update_of_ne nb ..).trans (same k lt))
  have installed : out.reg (edgeReg side (!f))=s.reg (adjReg side f) := by
    have ne : edgeReg side (!f)≠curReg side := by cases side <;> cases f <;> decide
    simp only [out,mid,Store.put,Function.update_of_ne ne,Function.update_self]
    exact same _ (by cases side <;> cases f <;> decide)
  refine ⟨out,?_,mh.trans uh,⟨cur,?_,?_,?_⟩,rest⟩
  · simp [move,Script.exec,seek,choose,assign,Atom.exec,Assignment.eval,out,mid]
  · exact (rest _ (by cases side <;> decide) (by cases side <;> decide) (by cases side <;> cases f <;> decide)).trans axis.gate
  · intro d
    cases f <;> cases d
    · exact (rest _ (by cases side <;> decide) (by cases side <;> decide) (by cases side <;> decide)).trans (axis.edge false)
    · have z := hi.1;have enough : 0<w.atIndex := by simpa using (show w.lo<w.atIndex from can).trans_le' (Nat.zero_le _)
      simpa [v,Window.move,enough] using installed.trans adj
    · simpa [v,Window.move] using installed.trans adj
    · exact (rest _ (by cases side <;> decide) (by cases side <;> decide) (by cases side <;> decide)).trans (axis.edge true)
  · intro d
    exact (rest _ (by cases side <;> cases d <;> decide) (by cases side <;> cases d <;> decide)
      (by cases side <;> cases d <;> cases f <;> decide)).trans (axis.dirs d)

end DCH.Merger.Physical.BridgeCode
