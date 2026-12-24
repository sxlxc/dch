module
public import DCH.Unified.Merger.TwoPhaseEngine.GuardPair
public import DCH.Unified.Merger.TwoPhaseEngine.SplitLaunch
public import DCH.Unified.Merger.TwoPhaseEngine.CursorWalk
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
open SymbolicApply DisjointCoreCreate.Anchors
variable {S T : Finset Point} {H : Finset Shortcut} {c : PointCertificate S T H}
  {s u t : State} {l r : ColumnRay.Shot} {z : SiteData} {g : Heap} {i n : ℕ}
  {τ : Params} {sd : Bool} {x : Data}

def shootSplit : Machine :=
  .seq (port 27) (launchSplit.toRoutine (port 27)) (.seq (port 27) Wing.fromWest (Wing.shootGuarded true))

/-- A walk starting at the low cursor of the divided site. The paths and
window are heap predicates, independent of the contents of the ray bank. -/
def Aim (x : Data) (sd : Bool) (τ : Params) (c : PointCertificate S T H)
    (h : Heap) (l r : ColumnRay.Shot) (n : ℕ) (lo hi : Line) :=
  let w := (l.bound true).vertex
  ∃ (loc : Point → Loc) (start : Point) (v : ColumnRay.Window), ∃ f b ls rs steps,
    l.l = .ptr (loc start).addr ∧
    (∃ row, h.lookup (loc start).addr = some row ∧ row 2 = .ptr (loc start).cache) ∧
    Wing.Path true T H τ b loc ∧ (Exact.point w).ready b ∧
    (∀ z ∈ ClippedChain T H, Exact.XSign true (Exact.point w) τ (loc z)) ∧
    InnerSpan (UpperChain T) (w.eval τ).1 ∧ Seed.Contains b h ∧
    start ∈ ClippedChain T H ∧ Wing.Before true start (w.eval τ).1 ∧
    Wing.Budget true T H start (w.eval τ).1 steps ∧
    Adjacent (ClippedChain T H) (v.l.eval τ) (v.r.eval τ) ∧
    loc (v.l.eval τ) = v.l ∧ loc (v.r.eval τ) = v.r ∧ Exact.Bracket τ v (w.eval τ) ∧
    v.l ∈ x.lane sd ∧ v.r ∈ x.lane sd ∧
    Wing.ThroughPair x sd τ f h c l r v ls rs lo hi ∧
    Wing.rate*steps + C_slice*(ls.length + rs.length) ≤ C_slice*n

def Landed (x : Data) (sd : Bool) (τ : Params) (c : PointCertificate S T H)
    (h : Heap) (l r : ColumnRay.Shot) (out : Heap) :=
  (∃ mid, Changes (l.cells true) h mid ∧ Changes (r.cells false) mid out) ∧
  (∀ j, j ∈ out ↔ j ∈ h) ∧ ColumnRay.Done x sd τ c l true out ∧
    ColumnRay.Done x sd τ c r false out

def Guarded (x : Data) (sd : Bool) (τ : Params) (c : PointCertificate S T H)
    (l r : ColumnRay.Shot) (out : Heap) :=
  ∃ v : ColumnRay.Window, Wing.Guards out l r v ∧ v.l ∈ x.lane sd ∧ v.r ∈ x.lane sd ∧
    Adjacent (ClippedChain T H) (v.l.eval τ) (v.r.eval τ) ∧ Exact.Bracket τ v c.origin

def rayCost (n : ℕ) := 20 + (231 + C_slice * (n + 8))

theorem Branch.shoot {lo hi : Line} (br : Branch z u t g i l r)
    (hp : s.heap = t.heap) (head : s.reg (port 0) = .ptr l.site.addr)
    (aim : Aim x sd τ c t.heap l r n lo hi) :
    ∃ y, shootSplit.Runs s y (rayCost n) s.size ∧ Landed x sd τ c t.heap l r y.heap ∧
      Guarded x sd τ c l r y.heap ∧ y.heap.lookup l.line.addr = some (lineRow lo) ∧
      y.heap.lookup r.line.addr = some (lineRow hi) := by
  obtain ⟨loc,start,v,f,b,ls,rs,steps,ptr,row,path,ready,signs,dom,sub,m,lt,
    budget,adj,lv,rv,hit,ml,mr,pair,price⟩ := aim
  obtain ⟨a,one,eq,at_,ha,hb⟩ := br.launch hp head ptr row
  rw [← eq] at sub pair
  obtain ⟨u,walk,keep,found,_⟩ := Wing.fromWest_runs path ready signs dom sub at_ m lt budget
  obtain ⟨pl,pr⟩ := Wing.found_caches path found adj lv rv hit
  rw [← keep.1] at pair
  obtain ⟨y,k,mid,two,_,cl,cr,keys,_,dl,dr,guards,wl,wr,cost⟩ :=
    Wing.shootGuarded_runs pair ((keep.2 _ (by decide) (by decide)).trans ha)
      ((keep.2 _ (by decide) (by decide)).trans hb) pl pr
  rw [keep.1,eq] at cl keys
  have shots := (Routine.seq_runs (port 27) walk two).mono le_rfl (max_le le_rfl walk.output_size)
  refine ⟨y,(Routine.seq_runs (port 27) one shots).mono ?_
    (max_le le_rfl one.output_size),⟨⟨mid,cl,cr⟩,keys,dl,dr⟩,⟨v,guards,ml,mr,adj,?_⟩,wl,wr⟩
  · simp only [rayCost,Nat.mul_add] at cost price ⊢
    omega
  rwa [pair.left.vertex] at hit

end Refine

end DCH.Unified.Merger.TwoPhaseEngine
