module
public import DCH.Unified.Merger.TwoPhaseEngine.RayGap
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay CertRefine Direct DisjointCoreTwoPhase.Scan
open scoped Classical

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {v u : Loc} {pre us : List Loc}

variable {a b : Loc} {cur : Word} {vs : List Loc}

theorem Origin.route (src : Origin x sd back τ a b cur vs)
    (p : Profile x sd τ T G) (setup : Setup x sd τ f c j back) (pin : PinnedLane x f sd) (clearRows : PinnedLane.Explicit x f sd)
    (sg : Accurate x sd τ j.line) (edge : Adjacent (ClippedChain T G) (a.eval τ) (b.eval τ))
    (col : c.origin.1 ∈ Set.Icc (a.eval τ).1 (b.eval τ).1)
    (ord : vs.Pairwise (Scan.Before τ)) (dir : ∀ w ∈ vs, ahead back c.origin (w.eval τ)) :
    ∃ paid out, Route x sd τ f c (full j) back cur vs paid out ∧ WallOn x sd out := by
  obtain ⟨pre,w,tail,eq,seq,start⟩ := src
  have step : Directed x sd back w (if back then a else b) := ⟨_,_,eq⟩
  have surface := p.surface pin setup sg
  rcases start with ⟨rfl,rfl⟩|⟨gap,rfl⟩
  · have clear := (p.clear _ step.mem.1).mp (by cases back;exact edge.1;exact edge.2.1)
    have near : ahead (!back) c.origin ((if back then b else a).eval τ) := by
      cases back;exact col.1;exact col.2
    obtain ⟨_,ray,wall⟩ := surface.exterior setup pin clearRows eq (.inl ⟨clear,near⟩) seq ord dir
    exact ⟨_,_,ray.direct,wall⟩
  obtain ⟨k,mk,own,tip,left,right⟩ := p.gap (back:=back) pin edge step.mem.1 gap
  have cover := step.cover (j:=j) pin clearRows mk own
  cases test : side j.line (sample x sd back w)
  · rw [tip] at test
    obtain ⟨arc,l,r,_⟩ := p.cuts k mk
    have br := incident_face setup arc (sg _ l) (sg _ r)
      (by cases back <;> simp only [Bool.false_eq_true,ite_false,ite_true,left,right]
          · exact col.2
          exact col.1)
      test (.inl (by cases back <;> simp only [Bool.false_eq_true,ite_false,ite_true,left,right]
                     · exact col.1
                     exact col.2))
    have path := step_path pin clearRows eq
    have ts : samples x sd back vs = points x sd back ((if back then a else b)::tail) := by
      rw [←seq];cases back <;> simp [ColumnRay.order,samples,points]
    rw [←ts] at path
    exact ⟨_,_,cover.hit path test br,by simp [WallOn,record]⟩
  obtain ⟨_,ray,wall⟩ := surface.exterior setup pin clearRows eq (.inr test) seq ord dir
  rw [tip] at test
  exact ⟨_,_,cover.miss test ray,wall⟩

end DCH.Unified.Merger.TwoPhaseEngine.Wing
