module

public import DCH.Unified.Merger.MergerInit.Reclaim
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical



variable {d d' : Directory} {root : ℕ} {I : Inputs} {loc : LocatorTable} {owned : Rows 10}

private theorem rebase {g : Rows 10} (same : ∀ p ∈ I.points, d'.base p = d.base p)
    (a : (∀ p ∈ I.points, d.base p ∉ g.keys) ∧ Set.InjOn d.base (↑I.points : Set Point)) :
    (∀ p ∈ I.points, d'.base p ∉ g.keys) ∧ Set.InjOn d'.base (↑I.points : Set Point) := by
  refine ⟨fun p m => by rw [same p m];exact a.1 p m,?_⟩
  intro p hp q hq e
  exact a.2 hp hq ((same p hp).symm.trans (e.trans (same q hq)))

private theorem rebaseCore (same : ∀ p ∈ I.points, d'.base p = d.base p)
    (a : CoreRep d root I loc owned) : CoreRep d' root I loc owned := by
  have chain {xs : List Physical.Cell} {ps tag g} (c : ChainRep d tag ps xs g)
      (sub : ∀ p ∈ ps, p ∈ I.points) : ChainRep d' tag ps xs g := by
    refine ⟨c.points,?_,c.unique,c.size,c.links,c.rows,c.cover⟩
    intro v m
    have hit : v.point ∈ ps := by rw [← c.points];exact List.mem_map_of_mem m
    exact (c.based v m).trans (same v.point (sub _ hit)).symm
  obtain ⟨x,y,out,f,g,load,rest⟩ := a.graph
  obtain ⟨l,r,eq,dis,u,v⟩ := load.parts
  exact ⟨⟨x,y,out,f,g,⟨l,r,eq,dis,chain u (fun _ m => Tie.side_in (d:=false) m),
    chain v (fun _ m => Tie.side_in (d:=true) m)⟩,rest⟩,rebase same a.bases⟩

theorem FullMergerState.rep_congr_dir (a : FullMergerState d root I loc owned)
    (same : ∀ p ∈ I.points, d'.base p = d.base p) : FullMergerState d' root I loc owned := by
  refine ⟨a.legal,?_,?_,a.geometry,a.directions,a.valid_loc,rebase same a.base_disjoint,?_,?_,
    a.live_space,a.lower⟩
  · obtain ⟨core,aux,dir,h,rep,tail⟩ := a.layout.parts
    exact ⟨core,aux,dir,h,rebaseCore same rep,tail⟩
  · obtain ⟨base,g,old,h,src,tail⟩ := a.published
    obtain ⟨dir,core,l,r,xs,ys,x,y,rep,rest⟩ := src.parts
    exact ⟨base,g,old,h,⟨⟨dir,core,l,r,xs,ys,x,y,rebaseCore same rep,rest⟩,
      rebase same src.bases⟩,tail⟩
  · intro p m;rw [same p (Tie.visible_point m)];exact a.locator_base p m
  intro i r l j k e
  exact (a.closed_ptrs i r l j k e).imp_right
    (fun ⟨p,m,z⟩ => ⟨p,m,z.trans (same p m).symm⟩)

/-- Initial representation with the potential argument of the physical interface. -/
def InitRep (d : Directory) (root : ℕ) (I : Inputs) (loc : LocatorTable)
    (phi : ℕ) (owned : Rows 10) :=
  FullMergerState d root I loc owned ∧ phi = initPotential I

theorem FullMergerState.space (a : FullMergerState d root I loc owned) :
    owned.keys.card ≤ C_init*(1+I.left.length+I.right.length) :=
  a.live_space.trans (Nat.mul_le_mul_right _ ((show 1024 ≤ 25200 by decide).trans C_init_ge))

private theorem origins {U : Finset Point} {t : Params} {ms : List Marker} {vs : List Selected}
    (a : List.Forall₂ (Agrees U t) ms vs) (q : Point) :
    q ∈ vs.map Selected.origin ↔
      ∃ m ∈ ms, ∃ p, m.origin = .point p ∧ p.eval t = q := by
  induction a with
  | nil => simp
  | @cons m v ms vs e _ ih =>
    obtain ⟨p,hm,eq⟩ := e.vertex
    rw [List.map_cons,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨u,h,x,o,r⟩)
      · exact ⟨m,List.mem_cons_self,p,hm,eq⟩
      exact ⟨u,.tail _ h,x,o,r⟩
    rintro ⟨u,h,x,o,r⟩
    rcases List.mem_cons.mp h with rfl|h
    · obtain rfl := SymX.point.inj (hm.symm.trans o)
      exact .inl (r.symm.trans eq)
    exact .inr ⟨u,h,x,o,r⟩

/-- Credit is charged on the original coordinates represented by the
published origin markers, including when a coordinate occurs on both sides. -/
theorem FullMergerState.selected_iff (a : FullMergerState d root I loc owned) (q : Point) :
    q ∈ selectedPoints I ↔ q ∈ I.points ∧ ∃ side, q ∈ I.side side ∧
      ∀ᶠ t in levels, ∃ m ∈ Packed.selected I side, ∃ p, m.origin = .point p ∧
        p.eval t = (TaggedPoint.mk q (Seed.label side)).eval t := by
  rw [selectedPoints,Finset.mem_filter]
  constructor
  · rintro ⟨m,side,h,ev⟩
    refine ⟨m,side,h,?_⟩
    filter_upwards [ev,a.initialReal_spec side] with t old now
    obtain ⟨b,e,r⟩ := old
    obtain ⟨c,z,_,rows⟩ := now
    obtain rfl := Option.some.inj (e.symm.trans z)
    exact (origins rows _).mp r
  rintro ⟨m,side,h,ev⟩
  refine ⟨m,side,h,?_⟩
  filter_upwards [ev,a.initialReal_spec side] with t rows now
  obtain ⟨b,e,_,p⟩ := now
  exact ⟨b,e,(origins p _).mpr rows⟩

end DCH.Unified.Merger.MergerInit
