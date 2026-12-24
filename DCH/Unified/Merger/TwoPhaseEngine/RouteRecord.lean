module
public import DCH.Unified.Merger.TwoPhaseEngine.LiveChildren
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay CertRefine Refine
open scoped Classical

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f h ext : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {cur : Word} {vs paid : List Loc} {out : Line}

def WallOn (x : Data) (sd : Bool) (out : Line) :=
  out.hitB = none → ∀ a ∈ out.hitA, a ∈ x.lane sd

/-- Reconstruct the child from the named line of the very same ray.
A cache pointer alone does not specify the logical point of a wall hit. -/
theorem Route.written (route : Route x sd τ f c (full j) back cur vs paid out)
    (setup : Setup x sd τ f c j back) (done : ColumnRay.Done x sd τ c j back h)
    (line : h.lookup j.line.addr = some (lineRow out))
    (wall : WallOn x sd out) (pin : PinnedLane x ext sd) :
    ∃ y, Written h j back y ∧ (boundary y back).matches τ back (.selected c) ∧
      siteReserve y = siteReserve j.site ∧ Inscribed x sd h (boundary y back) ∧
      Wall ext (boundary y back) := by
  obtain ⟨_,_,a,b,rt,_,⟨_,ori,br⟩,rfl,_⟩ := route
  obtain ⟨a',b',rt',p,q,hdr,bd,_⟩ := done
  have geom : Scan.Geometry τ j.site back j.line a b c :=
    br.elim (fun valid => valid.geometry setup.edge setup.origin setup.vertex)
      (fun contact => ⟨setup.edge,setup.vertex,setup.origin,contact⟩)
  let y := Scan.finished j.site back j.line a b rt
  have e : boundary y back = Scan.installHit (j.bound back) j.line a b rt := by
    cases back <;> rfl
  refine ⟨y,⟨⟨a,b,rt,rfl⟩,⟨p,q,?_⟩,?_⟩,geom.matches,?_,?_,?_⟩
  · cases back <;> exact hdr
  · cases back <;> exact bd
  · cases back <;> rfl
  · rw [e]
    intro d md
    obtain rfl := Option.mem_some_iff.mp (show d ∈ some (Scan.record j.line a b rt) from md)
    refine ⟨line,?_⟩
    simpa [Scan.record] using ori
  rw [e]
  intro d md
  obtain rfl := Option.mem_some_iff.mp (show d ∈ some (Scan.record j.line a b rt) from md)
  exact fun nil u mu => pin.caches _ (wall nil u mu)

end DCH.Unified.Merger.TwoPhaseEngine.Wing
