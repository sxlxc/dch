module
public import DCH.Unified.Merger.TwoPhaseEngine.SplitMark
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply PerturbCmp Overlay Set
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {s u t : State}
  {z : SiteData} {i : ℕ} {l r : ColumnRay.Shot} {g h : Heap} {loc : Point → Loc}
  {a d : SiteEnd S T H} {p : PayloadState S} {q : PayloadQuery p a d} {start : Point}


open OracleArray
variable {v : SiteInput S} {xs ys ls rs : Slice (SiteInput S)} {e f : SiteEnd S T H}
  {mid : List (StoredBand S T H)} {k : ℕ} {W : EdgeWindows S (discretize T H)}

/-- The bit read by the machine agrees with either constructor of the
geometric decomposition, including a zero-width child at a contact. -/
theorem Children.flag (kids : Children W a d v xs ys e f ls rs mid k) :
    decide (Wing.height T H v.p ≤ v.p.2) = !mid.isEmpty := by
  cases kids with
  | selected c org _ _ =>
    have inside := c.inside
    rw [←discretize_exact,org] at inside
    have lt := (interior_iff_roof.mp inside).2
    exact decide_eq_false lt.not_ge
  | inverted left right hit =>
    have lt := hit.polarity _ ⟨hit.left.2,hit.right.1⟩
    rw [←RoofSite.vertex_height v.ray.vertex] at lt
    exact decide_eq_true lt.le

def detectSplit : Machine := .seq (port 27) classifySplit (markSplit.toRoutine (port 27))

theorem Branch.detect (W : EdgeWindows S (discretize T H)) (br : Branch z u t g (i+1) l r) (free : q.colors.Uncolored (i+1))
    (rows : SliceRows a.point d.point p.rows) (points : z.inner.map (Loc.eval τ) = p.rows.items.map SiteInput.p)
    (model : RoofSite S T (discretize T H) H a.point.1 d.point.1)
    (hp : s.heap = t.heap) (head : s.reg (port 0) = .ptr l.site.addr)
    (ptr : l.l = .ptr (loc start).addr)
    (row : ∃ e, t.heap.lookup (loc start).addr = some e ∧ e 2 = .ptr (loc start).cache)
    (path : Wing.RawPath true T τ h loc) (sub : CertRefine.Seed.Contains h t.heap)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (mem : start ∈ ClippedChain T ∅) (le : start.1 ≤ a.point.1)
    (cached : ∀ w ∈ z.inner, TaggedPointRow h w.cache w.point)
    (xs : ∀ w ∈ z.inner, ∀ x ∈ ClippedChain T ∅, Exact.XSign true (Exact.point w) τ (loc x))
    (ss : ∀ w ∈ z.inner, ∀ x y, Adjacent (ClippedChain T ∅) x y →
      Exact.SideSign true (Exact.point w) τ (loc x) (loc y)) :
    let v := (p.rows.get i free.real.2).p
    let fee := classifyFee T H start v + 1 + 14
    ∃ y e f ls rs mid k,
      Children W a d (p.rows.get i free.real.2) (p.rows.left (i+1) free.real.2)
        (p.rows.right (i+1) free.real.2) e f ls rs mid k ∧
      detectSplit.Runs s y fee s.size ∧ Hardware.Audited detectSplit s y fee s.size ∧
      y.reg (port 0) = .ptr l.site.addr ∧ bankRegs y 10 = .ptr l.site.addr ∧
        bankRegs y 11 = .ptr r.site.addr ∧
      y.reg (port 14) = Shadow.bit (!mid.isEmpty) ∧
      ((!mid.isEmpty) = true → FacingPorts y l r) ∧
        y.heap = (if !mid.isEmpty then flagged l r t.heap else t.heap) ∧
      Changes [(l.bound true).addr,(r.bound false).addr] t.heap y.heap ∧
      (∃ w ∈ z.inner, w.eval τ = v ∧ Wing.Found true T ∅ τ loc w y ∧ bankRegs y 6 = .ptr w.cache) ∧
      1 + probeBudget S a.point.1 e.point.1 + probeBudget S f.point.1 d.point.1 ≤
        probeBudget S a.point.1 d.point.1 := by
  intro v fee
  obtain ⟨_,e,f,ls,rs,mid,k,kids,_,_,_,_,_,_,_,_,dec⟩ := br.children free rows points W model
  obtain ⟨m,go,_,heap,pl,pr,bit,w,mw,ew,found⟩ := br.classify free rows points model hp head ptr
    row path sub cuts mem le cached xs ss
  rw [kids.flag] at bit
  obtain ⟨y,mark,root,bank,flag,ports,out,changes⟩ := br.mark heap pl pr bit
  have run : detectSplit.Runs s y fee s.size :=
    (Routine.seq_runs (port 27) go mark).mono le_rfl (max_le le_rfl go.output_size)
  refine ⟨y,e,f,ls,rs,mid,k,kids,run,Hardware.audited run,root,by rw [bank];exact pl,by rw [bank];exact pr,
    flag,ports,out,changes,⟨w,mw,ew,?_⟩,dec⟩
  unfold Wing.Found
  rw [bank];exact found

end DCH.Unified.Merger.TwoPhaseEngine.Refine
