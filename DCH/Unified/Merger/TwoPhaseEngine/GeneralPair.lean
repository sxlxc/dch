module
public import DCH.Unified.Merger.TwoPhaseEngine.ShootGeneral
public import DCH.Unified.Merger.TwoPhaseEngine.CutBracket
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

open ColumnRay CertRefine SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan
namespace Wing

open FingerTree24Mut
variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f h g : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {cur : Word} {s : State}

variable {a b : ColumnRay.Shot} {v : ColumnRay.Window}

theorem general_of_site (site : ColumnRay.Site x sd τ f h c a b v) :
    ∃ l r, GeneralPair x sd τ f h c a b v (charged τ c x sd true a v.left)
      (charged τ c x sd false b v.right) l r := by
  have o := outward_of_site site
  obtain ⟨lp,ml,rp,mr⟩ := o.paths
  obtain ⟨left,right,_⟩ := List.pairwise_append.mp o.sorted
  obtain ⟨l,xl⟩ := exterior_of_plan o.live o.inj o.left left lp ml
  obtain ⟨r,xr⟩ := exterior_of_plan o.live o.inj o.right right rp mr
  obtain ⟨_,_,pair⟩ := site_consecutive site
  obtain ⟨row,rd,nxt,_⟩ := o.live.row pair
  refine ⟨l,r,o.sub,o.sorted,setup_of_plan o.left,setup_of_plan o.right,o.fst,o.snd,o.sep,
    ⟨_,o.sub _ _ (o.live.cache v.l ml),rfl⟩,⟨_,o.sub _ _ (o.live.cache v.r mr),rfl⟩,
    _,_,⟨row,o.sub _ _ rd,?_⟩,xl.direct,xr.direct⟩
  rw [ite_eq_left (show row 1 = .ptr v.r.addr from nxt)]
  exact ⟨rfl,rfl⟩

structure CutSurface (τ : Params) (k : Cut) (c : PointCertificate S T G) : Prop where
  lt : (k.left.eval τ).1 < (k.right.eval τ).1
  mem : (⟨k.left.eval τ,k.right.eval τ,lt⟩ : Shortcut) ∈ G
  l : k.left.eval τ ∈ clippedRegion (upperClosure T) G
  r : k.right.eval τ ∈ clippedRegion (upperClosure T) G
  loc : c.origin.1 ∈ Set.Icc (k.left.eval τ).1 (k.right.eval τ).1

variable {k : Cut} {tip : Loc} {i : ℕ} {vs : List Loc}

def hitLine (d : Line) (k : Cut) := record d k.left (some k.right) (some k.addr)

def Billed (x : Data) (sd : Bool) (τ : Params) (c : PointCertificate S T G)
    (j : ColumnRay.Shot) (back : Bool) (k : Cut) (vs : List Loc) :=
  if Scan.side j.line (outerTip back k) then charged τ c x sd back j vs else []

structure CutRay (x : Data) (sd : Bool) (τ : Params) (f : Heap) (c : PointCertificate S T G)
    (j : ColumnRay.Shot) (back : Bool) (k : Cut) (i : ℕ) (tip : Loc) (vs : List Loc)
    : Prop extends Covered x sd f j back k i tip where
  setup : Setup x sd τ f c j back
  signs : CorrectSign τ j.line k.left ∧ CorrectSign τ j.line k.right
  path : DisjointCoreTwoPhase.Path f back j.stop (.ptr tip.addr) (Direct.samples x sd back vs)
  outside : Scan.side j.line (outerTip back k) = true →
    ∃ out, ExteriorRay x sd τ f c j back tip vs out

theorem CutRay.route (ray : CutRay x sd τ f c j back k i tip vs) (face : CutSurface τ k c) :
    ∃ out, Route x sd τ f c j back (.ptr i) vs (Billed x sd τ c j back k vs) out ∧
      (Scan.side j.line (outerTip back k) = false → out = hitLine j.line k) := by
  unfold Billed
  cases hit : Scan.side j.line (outerTip back k)
  · have br := cut_bracket ray.setup ray.signs.1 ray.signs.2 face.lt face.mem face.l face.r
      face.loc hit
    exact ⟨_,ray.toCovered.hit ray.path hit br,fun _ => rfl⟩
  obtain ⟨out,ext⟩ := ray.outside hit
  exact ⟨_,ray.toCovered.miss hit ext,by simp⟩

end Wing
end DCH.Unified.Merger.TwoPhaseEngine
