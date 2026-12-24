module
public import DCH.Unified.Merger.TwoPhaseEngine.CellMachine
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Refine
open Archive
open SplitterFast (fastSplitter)
variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
  {x : Data} {sd : Bool} {τ : Params} {s t u : State} {g : Heap} {w : Word}
  {n k limit : ℕ}

variable {j : Job S T H} {l r : ColumnRay.Shot} {i : ℕ} {c : PointCertificate S T H}
  {q : PayloadQuery j.state j.a j.d}

def Fits (j : Job S T H) (c : PointCertificate S T H) (i : ℕ) (hi : i < j.state.rows.size) :=
  c.origin = (j.state.rows.get i hi).p ∧ j.a.Ordered (.selected c) ∧ (SiteEnd.selected c).Ordered j.d

def Above (U : Finset Point) (j : Job S T H) :=
  ∀ x ∈ Set.Ioo j.a.point.1 j.d.point.1, roof (UpperChain S) x < roof (UpperChain U) x

theorem Fork.resolve (fork : Fork s t j w g n i l r) (src : Source x sd τ s j w g n)
    (free : q.colors.Uncolored (i+1)) (W : EdgeWindows S U)
    (model : RoofSite S T U H j.a.point.1 j.d.point.1) (pos : Above U j) :
    ∃ c, Fits j c i free.real.2 ∧
      1 + probeBudget S j.a.point.1 c.origin.1 + probeBudget S c.origin.1 j.d.point.1 ≤
        j.budget := by
  obtain ⟨_,_,_,br,_⟩ := fork
  obtain ⟨hi,p,b,xs,ys,mid,k,kids,_,_,_,_,_,_,_,_,dec⟩ :=
    br.children free src.rows src.points W model
  cases kids with
  | selected cert org lo hi => exact ⟨cert,⟨org,lo,hi⟩,dec⟩
  | inverted e f hit =>
    exact ((hit.polarity _ ⟨hit.left.2,hit.right.1⟩).not_gt
      (pos _ ⟨hit.left.1.trans_lt hit.left.2,hit.right.1.trans_le hit.right.2⟩)).elim

def Written (h : Heap) (j : ColumnRay.Shot) (back : Bool) (z : SiteData) :=
  (∃ a b rt, z = Scan.finished j.site back j.line a b rt) ∧
  (∃ p q, h.lookup z.addr = some (siteRow z j.p j.q p q j.work)) ∧
  h.lookup (j.bound back).addr = some (boundRow (boundary z back) j.stop)

def Inscribed (x : Data) (sd : Bool) (h : Heap) (b : BoundRec) :=
  ∀ d ∈ b.line, h.lookup d.addr = some (lineRow d) ∧
    ∀ u ∈ d.hitA, ∀ v ∈ d.hitB, ColumnRay.Oriented x sd u v

theorem Landed.written {h : Heap} (out : Landed x sd τ c t.heap l r h) :
    ∃ y z, Written h l true y ∧ Written h r false z ∧
      y.hi.matches τ true (.selected c) ∧ z.lo.matches τ false (.selected c) ∧
      siteReserve y = siteReserve l.site ∧ siteReserve z = siteReserve r.site ∧
      Inscribed x sd h y.hi ∧ Inscribed x sd h z.lo := by
  obtain ⟨_,_,⟨a,b,rt,p,q,rd,bd,line,hit,ori⟩,⟨u,v,d,f,g,lk,bd2,line2,other,ori2⟩⟩ := out
  refine ⟨_,_,⟨⟨a,b,rt,rfl⟩,⟨p,q,rd⟩,bd⟩,⟨⟨u,v,d,rfl⟩,⟨f,g,lk⟩,bd2⟩,hit,other,rfl,rfl,?_,?_⟩
  · intro z mz
    obtain rfl := Option.mem_some_iff.mp (show z ∈ some (Scan.record l.line a b rt) from mz)
    exact ⟨line,ori _ rfl⟩
  intro z mz
  obtain rfl := Option.mem_some_iff.mp (show z ∈ some (Scan.record r.line u v d) from mz)
  exact ⟨line2,ori2 _ rfl⟩

def westJob (j : Job S T H) (c : PointCertificate S T H) (i : ℕ) (hi : i < j.state.rows.size)
    (y : SiteData) : Job S T H := ⟨y,j.a,.selected c,.fresh (j.state.rows.left (i+1) hi)⟩

def eastJob (j : Job S T H) (c : PointCertificate S T H) (i : ℕ) (hi : i < j.state.rows.size)
    (y : SiteData) : Job S T H := ⟨y,.selected c,j.d,.fresh (j.state.rows.right (i+1) hi)⟩

end Refine

end DCH.Unified.Merger.TwoPhaseEngine
