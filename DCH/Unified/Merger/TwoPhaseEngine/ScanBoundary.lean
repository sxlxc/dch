module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanPatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact GuardWindowBridge Schedule
variable {u : State} {p d : ColumnRay.Shot} {back : Bool} {z : Crossing.Contact}
  {e : EdgeEquality S T H} {a : Event} {xs : List Event} {lo hi : ℝ} {bank : State}

structure BoundaryData (h : Heap) (p : ColumnRay.Shot) (back : Bool) (z : Crossing.Contact)
    (τ : Params) (e : EdgeEquality S T H) (a : Event) : Prop where
  mark : Marked h p back
  data : PatchRows h (p.bound back) z back
  line : z.old = p.line
  geom : Crossing.Geometry z back τ e
  sep : a.row 2 = .ptr z.query.sep

theorem BoundaryData.keep (b : BoundaryData h p back z τ e a)
    (chg : Changes (d.cells (!back)) h g)
    (dis : (p.cells back).Disjoint (d.cells (!back)))
    (outside : z.query.sep ∉ d.cells (!back)) (cache : z.source.cache ∉ d.cells (!back)) :
    BoundaryData g p back z τ e a := by
  have head := chg.read (dis (a:=p.site.addr) (by simp [Shot.cells]))
  have bound := chg.read (dis (a:=(p.bound back).addr) (by simp [Shot.cells]))
  have line := chg.read (dis (a:=p.line.addr) (by simp [Shot.cells]))
  obtain ⟨_,lk,tail⟩ := b.mark.edge
  obtain ⟨_,rd,ptr⟩ := b.data.sep
  obtain ⟨_,lc,addr⟩ := b.data.cache
  have m : Marked g p back := ⟨head.trans b.mark.head,b.mark.link,bound.trans b.mark.bound,
    ⟨_,line.trans lk,tail⟩,b.mark.diff,b.mark.separate⟩
  exact ⟨m,⟨b.data.line,⟨_,m.bound⟩,by rw [b.line];exact m.edge,
    ⟨_,(chg.read outside).trans rd,ptr⟩,⟨_,(chg.read cache).trans lc,addr⟩,b.data.diff⟩,
    b.line,b.geom,b.sep⟩

def CrossLives (x : Data) (sd : Bool) (z : Crossing.Contact) :=
  z.source ∈ x.lane sd ∧ z.a ∈ x.lane (!sd) ∧ z.b ∈ x.lane (!sd)

theorem Logged.boundary {east : Bool} (log : Logged x sd h τ east e bank s t xs a)
    (input : Contact.Input x sd h τ S T H loc)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (roof : RoofSite S T (discretize T H) H lo hi) (range : e.point.1 ∈ Set.Icc lo hi)
    (prior : Seed.Contains h s.heap) (inc : Seed.Contains t.heap g)
    (m : Marked g p (!east)) :
    ∃ z, BoundaryData g p (!east) z τ e a ∧ z.source.cache ∈ h ∧ z.query.sep ∉ s.heap ∧ CrossLives x sd z := by
  obtain ⟨z,eq,old,geo,src,ma,mb,row,rd,link,fields⟩ := Contact.geometry log input cuts roof range p.line
  obtain ⟨_,_,_,hp,_,out⟩ := log
  obtain ⟨_,lk,_,_,_,ptr⟩ := input.lane.cache _ src
  have keep := out.frame _ _ (hp.symm ▸ prior _ _ lk)
  have fr := out.fresh.1
  rw [hp] at fr
  refine ⟨z,⟨m,⟨by rw [old];exact m.link,⟨_,m.bound⟩,by rw [old];exact m.edge,
    ⟨row,inc _ _ rd,?_,fields⟩,⟨_,inc _ _ keep,ptr⟩,by rw [old];exact m.diff⟩,
    old,geo,by rw [eq];exact out.sep⟩,Finmap.mem_of_lookup_eq_some lk,by rw [eq];exact fr,src,ma,mb⟩
  cases east <;> exact link

end DCH.Unified.Merger.TwoPhaseEngine.Refine
