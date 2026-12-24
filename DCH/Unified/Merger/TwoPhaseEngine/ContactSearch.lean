module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactTravel
public import DCH.Unified.Merger.TwoPhaseEngine.RawGeometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
  {xs ys : List Loc} {x y lo hi : ℝ} {e g : EdgeEquality S T H}
  {a b c d : Point} {loc out : Point → Loc}

theorem discover {windows : EdgeWindows S (discretize T H)}
    (hit : Discovered windows lo x hi e g) (roof : RoofSite S T (discretize T H) H lo hi)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (sg : Signs τ xs ys) (top : ∀ a ∈ xs, TaggedPointRow f a.cache a.point)
    (bottom : ∀ b ∈ ys, TaggedPointRow f b.cache b.point) (east : Bool) :
    Sweep f east τ xs ys (roofAt east S) (roofAt east T) (axis east x)
      (axis east (if east then g else e).point.1) := by
  have left := hit.left
  have right := hit.right
  have pos (z) (hz : z ∈ Set.Ioo e.point.1 g.point.1) :=
    raw_polarity cuts roof ⟨left.1.trans hz.1.le,hz.2.le.trans right.2⟩ (hit.polarity z hz)
  cases east
  · refine ⟨sg,top,bottom,neg_lt_neg left.2,?_,?_⟩
    · intro z hz
      change -x < z ∧ z < -e.point.1 at hz
      exact pos (-z) ⟨by linarith,by linarith [right.1]⟩
    simp only [roofAt,axis,Bool.false_eq_true,ite_false,neg_neg]
    exact e.height.symm.trans (raw_height cuts roof e ⟨left.1,left.2.le.trans right.1.le |>.trans right.2⟩)
  exact ⟨sg,top,bottom,right.1,fun z hz => pos z ⟨left.2.trans hz.1,hz.2⟩,
    g.height.symm.trans (raw_height cuts roof g ⟨left.1.trans (left.2.trans right.1).le,right.2⟩)⟩

def Starts (east : Bool) (S : Finset Point) (x : ℝ) (a b : Point) :=
  Arc east S a b ∧ axis east a.1 ≤ axis east x ∧ axis east x < axis east b.1

def Limit (east : Bool) (S U : Finset Point) (x y : ℝ) :=
  charge east * ((between east S x y).card + (between east U x y).card + 1)

/-- Obtain the two supporting edges by executing a scan in the indicated
direction. Its work depends only on the vertices strictly before the hit. -/
theorem Sweep.search (geom : Sweep f east τ xs ys (roofAt east S) (roofAt east U)
      (axis east x) (axis east y))
    (top : Road true f east τ xs S loc) (bot : Road false f east τ ys U out)
    (ab : Starts east S x a b) (cd : Starts east U x c d)
    (span : InnerSpan (UpperChain S) y) (span' : InnerSpan (UpperChain U) y)
    (one : ∀ z ∈ upperVertices S, z.1 ≠ y) (two : ∀ z ∈ upperVertices U, z.1 ≠ y)
    (cur : At s ⟨loc a,loc b,out c,out d⟩) (inc : CertRefine.Seed.Contains f s.heap) :
    ∃ t l r u v, (scan east).Runs s t (Limit east S U x y) s.size ∧
      Hardware.Audited (scan east) s t (Limit east S U x y) s.size ∧
      t.heap = s.heap ∧ Through east S y l r ∧ Through east U y u v ∧
      At t ⟨loc l,loc r,out u,out v⟩ ∧ Signal t false := by
  obtain ⟨l,r,n,le,hit,tr⟩ := top.travel ab.1 span one ab.2.1 ab.2.2 geom.width
  obtain ⟨u,v,m,le',hit',tr'⟩ := bot.travel cd.1 span' two cd.2.1 cd.2.2 geom.width
  have p := ab.1.points
  have q := cd.1.points
  obtain ⟨t,go,_,hp,done,sg⟩ := geom.runs tr tr'
    (by rw [col,col,top.eval _ p.1,top.eval _ p.2.1];exact ab.2)
    (by rw [col,col,bot.eval _ q.1,bot.eval _ q.2.1];exact cd.2) cur inc
  have run := go.mono (Nat.mul_le_mul_left (charge east)
    (Nat.add_le_add_right (Nat.add_le_add le le') 1)) le_rfl
  exact ⟨t,l,r,u,v,run,Hardware.audited run,hp,hit,hit',done,sg⟩

end DCH.Unified.Merger.TwoPhaseEngine.Contact
