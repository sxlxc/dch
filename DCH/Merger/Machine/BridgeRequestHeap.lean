module

public import DCH.Merger.Machine.BridgeRayDirectoryInit
public import DCH.Merger.Machine.BridgeCrossingDispatch
public import DCH.Merger.Machine.BridgeCaller

/-! State shared by calls dispatched by the repair queue. Installing a
public incoming bridge retains its two source threads, saved bypasses,
guards, and the private supporting-edge records of future requests. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RequestHeap
open PointerMachine FingerTree.Code SourceSplice CertificateDifference
open scoped Classical

structure World where
  xs : Bool→List Cell
  roots : Bool→ℕ
  loc : Point→ℕ
  bank : Bool→List Saved
  lo : Option Cell
  hi : Option Cell

structure World.Ready (W : World) (s : Mem) : Prop where
  threads : ∀ g,Thread s.heap (W.roots g) (W.xs g)
  headers : ∀ g,s.reg (header g)=.ptr (W.roots g)
  banks : ∀ g,SavedRows s g (W.xs g) (W.bank g)
  lookup : ∀ g,∀ c∈W.xs g,read s.heap c.addr 2=some (.ptr (W.loc c.point))
  alive : ∀ g,∀ c∈W.xs g,W.loc c.point∈s.heap.keys
  gl : s.reg 1=word W.lo
  gh : s.reg 3=word W.hi
  lv : ∀ c∈W.lo,HasPayload s.heap c
  hv : ∀ c∈W.hi,HasPayload s.heap c
  nul : s.reg 5=.nil
  zero : s.reg 19=.scalar 0

theorem payload {h k : Storage} (same : Preserves h k 5) {c : Cell} (r : HasPayload h c) : HasPayload k c := by
  obtain ⟨cell,row,lk,px,py⟩ := r
  have atX : read k c.base 0=some (.scalar c.point.1) := by rw [same.2 _ 0 (by decide)];simp [FingerTree.Code.read,lk,px]
  have atY : read k c.base 1=some (.scalar c.point.2) := by rw [same.2 _ 1 (by decide)];simp [FingerTree.Code.read,lk,py]
  obtain ⟨row',live,x'⟩ := fetch atX
  exact ⟨(same.2 _ 0 (by decide)).trans cell,row',live,x',by simpa [FingerTree.Code.read,live] using atY⟩

private theorem dirs {h k : Storage} (same : Preserves h k 5) {es} (r : Directory h es) : Directory k es := by
  induction r with
  | nil => exact .nil
  | cons e es a b c p _ ih =>
    exact .cons e es ((same.2 _ 0 (by decide)).trans a) ((same.2 _ 1 (by decide)).trans b)
      ((same.2 _ 2 (by decide)).trans c) (payload same p) ih

def stableReg (i : Reg) := i∉[36,37]

theorem World.Ready.lift {W : World} {s t : Mem} (r : W.Ready s) (same : Preserves s.heap t.heap 5)
    (regs : ∀ i,stableReg i → t.reg i=s.reg i) : W.Ready t := by
  refine ⟨fun g => VisibleFlags.Thread.copy (r.threads g) (fun i f ok => same.2 i f (by rcases ok with rfl|rfl|rfl <;> decide)),
    fun g => (regs _ (by unfold stableReg;cases g <;> decide)).trans (r.headers g),?_,
    fun g c m => (same.2 _ 2 (by decide)).trans (r.lookup g c m),fun g c m => same.1 ▸ r.alive g c m,
    (regs _ (by unfold stableReg;decide)).trans r.gl,(regs _ (by unfold stableReg;decide)).trans r.gh,fun c m => payload same (r.lv c m),
    fun c m => payload same (r.hv c m),(regs _ (by unfold stableReg;decide)).trans r.nul,(regs _ (by unfold stableReg;decide)).trans r.zero⟩
  intro g
  let old := r.banks g
  exact ⟨old.fits,old.live,old.sep,fun f => dirs same (old.rows f),fun f => (regs _ (by unfold stableReg;cases g <;> cases f <;> decide)).trans (old.heads f)⟩

theorem stored {h k : Storage} {p : Proposal} (same : Preserves h k 5) (own : read k p.row 5=read h p.row 5)
    (r : p.Stored h) : p.Stored k :=
  ⟨(same.2 _ 2 (by decide)).trans r.a,(same.2 _ 3 (by decide)).trans r.b,own.trans r.c,(same.2 _ 6 (by decide)).trans r.d,
    fun i => payload same (r.data i)⟩

def commit (loc : Point→ℕ) (h : Storage) (ev : Option ExecutedSearch) :=
  (ev.map (fun w => setField h (loc w.finish.2) 5 (.ptr (loc w.finish.1)))).getD h

theorem commit_frame (loc : Point→ℕ) (h : Storage) (ev : Option ExecutedSearch) : Preserves h (commit loc h ev) 5 := by
  cases ev with
  | none => exact Preserves.refl h 5
  | some w =>
    change Preserves h (setField h _ 5 _) 5
    unfold setField;split
    · exact Preserves.refl h 5
    next row lk => exact Preserves.edit lk 5 _

theorem commit_read {loc : Point→ℕ} {h : Storage} {ev : Option ExecutedSearch} {i : ℕ} (f : Fin 9)
    (away : ∀ w∈ev,i≠loc w.finish.2) : read (commit loc h ev) i f=read h i f := by
  cases ev with
  | none => rfl
  | some w =>
    have diff := away w rfl
    change read (setField h _ 5 _) _ _=_
    unfold setField;split;rfl;simp [FingerTree.Code.read,Finmap.lookup_insert_of_ne,diff]

end DCH.Merger.Physical.BridgeCode.RequestHeap
