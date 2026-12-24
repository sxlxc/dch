module
public import DCH.Unified.Merger.ColumnRay.Visited
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical
open DisjointCoreFront CertRefine PerturbCmp SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f frame : Rows} {sd : Bool} {τ : Params} {a b : Shot} {v : Window}

structure Site (x : Data) (sd : Bool) (τ : Params) (f frame : Rows) (c : PointCertificate S T G)
    (a b : Shot) (v : Window) : Prop where
  live : Direct.Live x f sd
  sub : Seed.Contains f frame
  inj : Set.InjOn Loc.addr {u | u ∈ x.lane sd}
  slice : ∃ pre post, x.lane sd = pre ++ v.all ++ post ∧
    a.stop = Direct.last pre ∧ b.stop = Direct.first post
  sorted : v.all.Pairwise (Before τ)
  left : Plan x sd τ f c a true v.left
  right : Plan x sd τ f c b false v.right
  fst : Present frame a true
  snd : Present frame b false
  sep : (a.cells true).Disjoint (b.cells false)

theorem Site.paths (site : Site x sd τ f frame c a b v) :
    Path f true a.stop (.ptr v.l.addr) (Direct.samples x sd true v.left) ∧
    On (x.lane sd) (.ptr v.l.addr) ∧
    Path f false b.stop (.ptr v.r.addr) (Direct.samples x sd false v.right) ∧
    On (x.lane sd) (.ptr v.r.addr) := by
  obtain ⟨pre,post,e,la,rb⟩ := site.slice
  have lh := (site.live.backward (xs:=pre) (vs:=v.left) (ys:=v.right ++ post)
    (by simpa [Window.all] using e)).1
  have rh := site.live.forward (xs:=pre++v.left) (vs:=v.right) (ys:=post)
    (by simpa [Window.all] using e)
  have last : Direct.last (pre ++ v.left) = .ptr v.l.addr := by
    simp [Direct.last,Window.left,DCH.Unified.JoinDelete.optPtr]
  rw [last] at lh
  rw [la,rb]
  exact ⟨lh,.inr ⟨v.l,by simp [e,Window.all,Window.left],rfl⟩,
    rh,.inr ⟨v.r,by simp [e,Window.all,Window.right],rfl⟩⟩

def C_ray := 6*C_slice + 184
def rayCost (x : Data) (sd : Bool) (τ : Params) (c : PointCertificate S T G)
    (a b : Shot) (v : Window) :=
  C_ray*(1+(charged τ c x sd true a v.left).length+(charged τ c x sd false b v.right).length)

theorem Site.cost (site : Site x sd τ f frame c a b v) {i j : ℕ}
    (l : i ≤ C_slice * tests x sd true a v.left + 91)
    (r : j ≤ C_slice * tests x sd false b v.right + 91) :
    1+(i+1+j) ≤ rayCost x sd τ c a b v := by
  obtain ⟨left,right,_⟩ := List.pairwise_append.mp site.sorted
  have hl := Nat.mul_le_mul_left C_slice (tests_charged site.left left)
  have hr := Nat.mul_le_mul_left C_slice (tests_charged site.right right)
  rw [Nat.mul_add,Nat.mul_comm C_slice 3] at hl hr
  simp only [rayCost,C_ray,Nat.mul_add,Nat.add_mul,mul_one,Nat.mul_assoc]
  omega

theorem Site.disjoint (site : Site x sd τ f frame c a b v) :
    (charged τ c x sd true a v.left).Disjoint (charged τ c x sd false b v.right) := by
  intro u hl hr
  have ml := touched_sublist.subset (charged_strict hl).1
  have mr := touched_sublist.subset (charged_strict hr).1
  exact (lt_irrefl _) ((List.pairwise_append.mp site.sorted).2.2 u ml u mr)

theorem Plan.visited {j : Shot} {back : Bool} {vs : List Loc} (p : Plan x sd τ f c j back vs)
    (E : List Overlay.Edge)
    (cols : vs.map (fun u => (u.eval τ).1) = E.map (Overlay.stopColumn back)) :
    tests x sd back j vs ≤ Overlay.counted back c.left.1 c.right.1 E + 1 :=
  Direct.swept_visited vs E p.edge p.origin cols p.roof

end DCH.Unified.Merger.ColumnRay
