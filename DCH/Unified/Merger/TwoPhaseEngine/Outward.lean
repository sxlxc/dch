module
public import DCH.Unified.Merger.TwoPhaseEngine.RayDomain
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


open ColumnRay CertRefine DisjointCoreTwoPhase.Scan
namespace Wing
variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f h : Heap} {sd east : Bool} {τ : Params} {a b : ColumnRay.Shot}
  {v : ColumnRay.Window} {s : State}

/-- Each outward path is contiguous on its own. The gap between
the two starts may contain arbitrarily many covered raw locators. -/
structure Outward (x : Data) (sd : Bool) (τ : Params) (f h : Heap)
    (c : PointCertificate S T G) (a b : ColumnRay.Shot) (v : ColumnRay.Window) : Prop where
  live : Direct.Live x f sd
  sub : Seed.Contains f h
  inj : Set.InjOn Loc.addr {u | u ∈ x.lane sd}
  interval : ∃ pre gap post, x.lane sd = pre ++ v.left ++ gap ++ v.right ++ post ∧
    a.stop = Direct.last pre ∧ b.stop = Direct.first post
  sorted : v.all.Pairwise (Scan.Before τ)
  left : ColumnRay.Plan x sd τ f c a true v.left
  right : ColumnRay.Plan x sd τ f c b false v.right
  fst : Present h a true
  snd : Present h b false
  sep : (a.cells true).Disjoint (b.cells false)

theorem outward_of_site (site : ColumnRay.Site x sd τ f h c a b v) :
    Outward x sd τ f h c a b v := by
  obtain ⟨pre,post,eq,stops⟩ := site.slice
  exact ⟨site.live,site.sub,site.inj,⟨pre,[],post,by simpa [ColumnRay.Window.all] using eq,stops⟩,
    site.sorted,site.left,site.right,site.fst,site.snd,site.sep⟩

theorem Outward.paths (o : Outward x sd τ f h c a b v) :
    DisjointCoreTwoPhase.Path f true a.stop (.ptr v.l.addr) (Direct.samples x sd true v.left) ∧
    v.l ∈ x.lane sd ∧
    DisjointCoreTwoPhase.Path f false b.stop (.ptr v.r.addr) (Direct.samples x sd false v.right) ∧
    v.r ∈ x.lane sd := by
  obtain ⟨pre,gap,post,eq,la,rb⟩ := o.interval
  have left := (o.live.backward (xs:=pre) (vs:=v.left) (ys:=gap ++ v.right ++ post)
    (by simpa using eq)).1
  have right := o.live.forward (xs:=pre++v.left++gap) (vs:=v.right) (ys:=post) eq
  have last : Direct.last (pre ++ v.left) = .ptr v.l.addr := by
    simp [Direct.last,ColumnRay.Window.left,DCH.Unified.JoinDelete.optPtr]
  rw [last] at left
  rw [la,rb]
  exact ⟨left,by simp [eq,ColumnRay.Window.left],right,by simp [eq,ColumnRay.Window.right]⟩

theorem Outward.bill (o : Outward x sd τ f h c a b v) {i j : ℕ}
    (l : i ≤ C_slice * tests x sd true a v.left + 91)
    (r : j ≤ C_slice * tests x sd false b v.right + 91) :
    1+(i+1+j) ≤ rayCost x sd τ c a b v ∧
    (charged τ c x sd true a v.left).Disjoint (charged τ c x sd false b v.right) := by
  obtain ⟨left,right,ord⟩ := List.pairwise_append.mp o.sorted
  constructor
  · have hl := Nat.mul_le_mul_left C_slice (tests_charged o.left left)
    have hr := Nat.mul_le_mul_left C_slice (tests_charged o.right right)
    rw [Nat.mul_add,Nat.mul_comm C_slice 3] at hl hr
    simp only [rayCost,C_ray,Nat.mul_add,Nat.add_mul,mul_one,Nat.mul_assoc]
    omega
  intro u hl hr
  exact (lt_irrefl _) (ord u (touched_sublist.subset (charged_strict hl).1) u
    (touched_sublist.subset (charged_strict hr).1))

end Wing

end DCH.Unified.Merger.TwoPhaseEngine
