module

public import DCH.Merger.ReestablishAnchorWing
public import DCH.Merger.ReestablishEventCount
public import DCH.Merger.ReverseJoinedRead
import Mathlib.Tactic

/-! Adjust the two facing rays of a reverse interval. Equalities are
already known. At selected endpoints use one candidate read and
an actual shot from the corresponding end of the local split array. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay OracleArray TreeSplitter Reestablish
open scoped Classical
variable {S V T E : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable T}
local notation "A" => ColumnArray (UpperChain T)
local notation "Bnd" => SiteBand S T G
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "End" => SiteEnd T S K
local notation "Inv" => StoredBand T S K
local notation "Ev" => PhaseEvent T S K

local notation "N" => PointCertificate T S K
local notation "C" => PointCertificate V S K
local notation "Old" => SiteEnd V S K
local notation "R" => discretize S K
local notation "D" => UpperChain (discretize S K)
local notation "W" => sharpWindows T (discretize S K)
variable {source : CandidateTable V} {v : SpliceView} {d : Bool} {x lo hi : ℝ}
  {p q : SiteEnd T S K} {s : HeldSites tab p q} {work : ℕ} {es : List (PhaseEvent T S K)}

def rayRow (a : N) : SiteInput T := ⟨a.origin,a.rays⟩

theorem read_ray (model : RoofSite T S R K lo hi)
    (array : AlignedArray D lo hi) (a : N) (dir : Bool)
    (inside : (SiteInput.exitPoint a dir).1∈Icc lo hi) :
    let shot := shootArray ((rayRow a).probe dir) (array.cursor (!dir))
    shot.point=some (SiteInput.exitPoint a dir) ∧ shot.tests≤closedColumns D lo hi+2 := by
  let win := sharpWindow D (upperChain_increasing R) lo hi
  let edges := if !dir then win.middle.reverse else win.middle
  have mem (e : Edge) : e∈edges ↔ e∈win.middle := by cases dir <;> simp [edges]
  have cover (z : Point) : Graph edges z ↔ Graph win.middle z := by simp only [Graph,mem]
  obtain ⟨on,front,unique⟩ := (rayRow a).probe_exit a rfl dir
  have hit := (win.graph inside).mpr ((graph_roof (upperChain_increasing R) _).mpr
    ⟨model.span inside,model.frontier_height front inside⟩)
  obtain ⟨good,ord⟩ := win.valid_ordered (upperChain_increasing R)
  have valid := fun e h => good e ((mem e).mp h)
  have found := shoot_correct _ edges _ on ((cover _).mpr hit) valid (by
    intro z ray geom
    apply unique _ ray
    rw [←model.clipped]
    apply (upperHull_iff_graph_or_ray z).mpr (.inl ?_)
    obtain ⟨e,he,edge⟩ := (cover z).mp geom
    exact ⟨e,by rw [win.split]; simp [he],edge⟩)
  have narrow := (sharpWindows_tight (S:=T) (U:=R) _ _ array.width).2
  have order : edges.Pairwise (fun a b => if !dir then b.Before a else a.Before b) := by
    cases dir
    · simpa [edges] using List.pairwise_reverse.mpr ord
    · simpa [edges] using ord
  have ends (e : Edge) (h : e∈edges) : if !dir then e.l.1≤hi else lo≤e.r.1 := by
    have pos := narrow e ((mem e).mp h)
    split <;> first | exact pos.1 | exact pos.2
  have bill := shoot_visited (!dir) lo hi valid order ends inside found.1
  have charged : counted (!dir) lo hi edges=counted (!dir) lo hi win.middle := by
    cases dir <;> simp [counted,edges,List.filter_reverse]
  rw [charged] at bill
  have count := win.counted_le (!dir) (a:=lo) (b:=hi) le_rfl le_rfl
  have eq := shootArray_exact ((rayRow a).probe dir) (array.cursor (!dir))
  rw [array.cursor_items (upperChain_increasing R)] at eq
  exact ⟨(congrArg Shot.point eq).trans found.1,(congrArg Shot.tests eq).trans_le (bill.trans (by omega))⟩

/-- Equalities require a tag read. A selection has the updated ray record
of its vertex, accessed by the stored locator, plus the exit shot. -/
inductive Adjust (array : AlignedArray D lo hi) (dir : Bool) : End → ℕ → Prop
  | equality (e : Y) : Adjust array dir (.equality e) 1
  | selected (a : N)
      (hit : (shootArray ((rayRow a).probe dir) (array.cursor (!dir))).point=some (SiteInput.exitPoint a dir)) :
      Adjust array dir (.selected a) (7+(shootArray ((rayRow a).probe dir) (array.cursor (!dir))).tests)

theorem adjust (model : RoofSite T S R K lo hi) (array : AlignedArray D lo hi)
    (dir : Bool) (u : End) (pos : (if dir then u.toRight else u.toLeft).1∈Icc lo hi) :
    ∃time,Adjust array dir u time ∧ time≤closedColumns D lo hi+9 := by
  cases u with
  | equality e => exact ⟨_,.equality e,by omega⟩
  | selected c =>
    have inside : (SiteInput.exitPoint c dir).1∈Icc lo hi := by cases dir <;> exact pos
    obtain ⟨hit,cost⟩ := read_ray model array c dir inside
    exact ⟨_,.selected c hit,by omega⟩

def ReadSite (finger : Cursor D x) (p q : End) (array : AlignedArray D p.point.1 q.point.1) (time : ℕ) : Prop :=
  ∃setup left right, ArrayRead finger p.point.1 q.point.1 array setup ∧
    Adjust array true p left ∧ Adjust array false q right ∧ time=setup+left+right+12

theorem open_le_closed (L : List Point) (lo hi : ℝ) :
    openColumns L lo hi≤closedColumns L lo hi := by
  apply List.countP_mono_left
  simp only [decide_eq_true_eq]
  exact fun _ _ h => Ioo_subset_Icc_self h

theorem read_site (finger : Cursor D x) (pos : x∈Icc p.point.1 q.point.1)
    (ready : HeldSites tab p q) (width : p.point.1<q.point.1) (model : RoofSite T S R K p.point.1 q.point.1) :
    ∃(a : AlignedArray D p.point.1 q.point.1) (time : ℕ), ReadSite finger p q a time ∧
      time+a.credit≤20*closedColumns D p.point.1 q.point.1+109 := by
  rcases ready.boundaries with same|⟨⟨u,⟨cell⟩,_,lu⟩,z,⟨last⟩,_,rz⟩
  · subst q;exact width.false.elim
  have vl (b : End) : b.toLeft.1≤b.point.1 := by cases b with | equality => rfl | selected c => exact c.origin_mem.1
  have vr (b : End) : b.point.1≤b.toRight.1 := by cases b with | equality => rfl | selected c => exact c.origin_mem.2
  have hl : p.toRight.1∈Icc p.point.1 q.point.1 := ⟨vr p,(p.exits_ordered u cell.order).trans ((vl u).trans lu)⟩
  have hr : q.toLeft.1∈Icc p.point.1 q.point.1 := ⟨rz.trans ((vr z).trans (z.exits_ordered q last.order)),vl q⟩
  obtain ⟨a,setup,read,used⟩ := finger.read_array pos
  obtain ⟨l,left,bill₁⟩ := adjust model a true p hl
  obtain ⟨r,right,bill₂⟩ := adjust model a false q hr
  have := open_le_closed D p.point.1 q.point.1
  exact ⟨a,_,⟨setup,l,r,read,left,right,rfl⟩,by omega⟩

end DCH.Merger.Historical
