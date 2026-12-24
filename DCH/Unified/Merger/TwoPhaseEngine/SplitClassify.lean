module
public import DCH.Unified.Merger.TwoPhaseEngine.RawGeometry
public import DCH.Unified.Merger.TwoPhaseEngine.ReverseAim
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

/-- Classify a divided site before either shot commits an established endpoint. -/
def classifySplit : Machine := .seq (port 27) (launchSplit.toRoutine (port 27))
  (.seq (port 27) Wing.rawFromWest Wing.aboveAt)

def classifyFee (T : Finset Point) (_H : Finset Shortcut) (start v : Point) :=
  20 + (Wing.rate * (openColumns (UpperChain (discretize T ∅)) start.1 v.1 + 2) +
    1 + (6+aboveCode.cost))

theorem Branch.classify (br : Branch z u t g (i+1) l r) (free : q.colors.Uncolored (i+1))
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
    let fee := classifyFee T H start v
    ∃ y, classifySplit.Runs s y fee s.size ∧ Hardware.Audited classifySplit s y fee s.size ∧
      y.heap = t.heap ∧ bankRegs y 10 = .ptr l.site.addr ∧ bankRegs y 11 = .ptr r.site.addr ∧
      (low y).reg 14 = Shadow.bit (decide (Wing.height T H v ≤ v.2)) ∧
      ∃ w ∈ z.inner, w.eval τ = v ∧ Wing.Found true T ∅ τ loc w y ∧ bankRegs y 6 = .ptr w.cache := by
  intro v fee
  obtain ⟨hi,hj,cache,eq,pos,_⟩ := br.geometry free rows points
  let w := z.inner[i]
  have mw : w ∈ z.inner := List.getElem_mem hj
  have hw : w.eval τ = v := eq
  obtain ⟨x,launch,heap,at_,pl,pr⟩ := br.launch hp head ptr row
  have atW : Wing.At x w (loc start) := by
    simpa only [Wing.At,Exact.Query.loaded,Exact.point,cache,w] using at_
  have dom : InnerSpan (UpperChain T) (w.eval τ).1 := by
    rw [hw]
    exact (discretize_innerSpan (T:=T) (H:=H) _).mp (model.outerSpan _ (Ioo_subset_Icc_self pos))
  have west : Wing.Before true start (w.eval τ).1 := by rw [hw]; exact le.trans pos.1.le
  have sub' : CertRefine.Seed.Contains h x.heap := by rw [heap];exact sub
  have cw := cached w mw
  obtain ⟨m,walk,keep,found,_⟩ := Wing.rawFromWest_runs path ⟨cw,cw,cw,cw⟩ (xs w mw) dom sub'
    atW mem west (Wing.cursor_budget T ∅ _ _)
  obtain ⟨y,test,hy,bank,out⟩ := found.raw_test path ((keep.2 _ (by decide) (by decide)).trans
    atW.2.2.2.2.1) cw (by rw [keep.1];exact sub') (ss w mw)
  have go := Routine.seq_runs (port 27) launch (Routine.seq_runs (port 27) walk test)
  rw [hw] at go out dom
  rw [Contact.raw_flag cuts (p.rows.get i free.real.2).ray.vertex dom] at out
  have run : classifySplit.Runs s y fee s.size :=
    go.mono le_rfl (max_le le_rfl (max_le launch.output_size (walk.output_size.trans launch.output_size)))
  refine ⟨y,run,Hardware.audited run,hy.trans (keep.1.trans heap),?_,?_,out,w,mw,hw,?_⟩
  · rw [bank];exact (keep.2 _ (by decide) (by decide)).trans pl
  · rw [bank];exact (keep.2 _ (by decide) (by decide)).trans pr
  unfold Wing.Found
  rw [bank];exact ⟨found,(keep.2 _ (by decide) (by decide)).trans atW.2.2.1⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
