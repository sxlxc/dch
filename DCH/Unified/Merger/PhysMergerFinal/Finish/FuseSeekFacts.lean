module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeekTriple
import Mathlib.Tactic

/-! Uniform incidence and ordering facts used by every physical probe. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open SpineCore.Init Overlay Start.Fixed
variable {J A : Inputs} {G : Finset Point} {name : TieBookWrapper.Name}
  {e : BoundRec} {job : Job} {east high : Bool} {pt : Point}
  {m : ℝ} {ll rr : Option Loc} {ray : Line}

structure ProbeFacts (x : Data) (A : Inputs) (τ : Params) (d : Bool) : Prop where
  legal : A.Legal
  cert : BareCertificate τ A x
  gp : GeneralPosition ((A.side (!d)).toFinset ∪ (A.side d).toFinset : Finset Point)
  dis : Disjoint (A.side (!d)).toFinset (A.side d).toFinset
  tips : ∀ c ∈ x.cuts d, ∀ q ∈ [c.left.point,c.right.point],
    q ∉ (x.lane d).map Loc.point → q.eval τ ∉ upperClosure (A.side d).toFinset
  third : ∀ c ∈ x.cuts d, ∀ v ∈ x.lane d,
    (v.eval τ).2 = edgeHeight (c.left.eval τ) (c.right.eval τ) (v.eval τ).1 →
    v.eval τ = c.left.eval τ ∨ v.eval τ = c.right.eval τ
  separate : ∀ c ∈ x.cuts d, ∀ l ∈ x.lane d, ∀ r ∈ x.lane d,
    ∀ a ∈ A.side (!d), ∀ z ∈ A.side (!d),
    (l.eval τ).1 < (r.eval τ).1 → a.1 < z.1 → ∀ m,
    edgeHeight (l.eval τ) (r.eval τ) m = edgeHeight (c.left.eval τ) (c.right.eval τ) m →
    edgeHeight (l.eval τ) (r.eval τ) m = edgeHeight a z m →
      ∀ t, edgeHeight (l.eval τ) (r.eval τ) t = edgeHeight (c.left.eval τ) (c.right.eval τ) t
  runs : ∀ c ∈ x.cuts d, ∀ l r, Bracket (x.lane d) c l r →
    ∀ v ∈ x.lane d, v.shortcut = some c.addr ↔
      (v.eval τ).1 ∈ Set.Ioo (l.eval τ).1 (r.eval τ).1


theorem facts (a : Supplied J G name root x h) (d : Bool) :
    ∀ᶠ τ in levels, ProbeFacts x (painted τ J G) τ d := by
  have table {b : Bool} {u : Loc} (m : u ∈ x.lane b) : Columns.side u.point = b := by
    apply source_side (I:=J) (K:=G)
    rw [←a.logic.sources]
    exact List.mem_map_of_mem m
  have triples := (eventually_all_finite (x.cuts d).finite_toSet).mpr
    fun c _ => (eventually_all_finite (x.lane d).finite_toSet).mpr
      fun v _ => third c.left.point c.right.point v.point
  have free := (eventually_all_finite (x.cuts d).finite_toSet).mpr
    fun c mc => (eventually_all_finite (x.lane d).finite_toSet).mpr
    fun l ml => (eventually_all_finite (x.lane d).finite_toSet).mpr
    fun r mr => (eventually_all_finite (x.lane (!d)).finite_toSet).mpr
    fun p mp => (eventually_all_finite (x.lane (!d)).finite_toSet).mpr
    fun q mq => Columns.disjoint l.point r.point c.left.point c.right.point p.point q.point
      (table ml) (table mr) (a.tags d _ mc).1 (a.tags d _ mc).2 (table mp) (table mq)
  have runs : ∀ᶠ τ in levels, ∀ c ∈ x.cuts d, ∀ l ∈ x.lane d, ∀ r ∈ x.lane d,
      Bracket (x.lane d) c l r → ∀ v ∈ x.lane d, v.shortcut = some c.addr ↔
        (v.eval τ).1 ∈ Set.Ioo (l.eval τ).1 (r.eval τ).1 := by
    refine (eventually_all_finite (x.cuts d).finite_toSet).mpr fun c mc =>
      (eventually_all_finite (x.lane d).finite_toSet).mpr fun l ml =>
      (eventually_all_finite (x.lane d).finite_toSet).mpr fun r mr => ?_
    by_cases br : Bracket (x.lane d) c l r
    · exact br.run.mono fun _ m _ => m.2
    exact Eventually.of_forall fun _ n => (br n).elim
  filter_upwards [a.logic.geometry,a.tips d,triples,free,runs,History.from_bare a.logic d]
    with τ geom hist clear sep run pair
  obtain ⟨pad,cert,_⟩ := geom
  obtain ⟨pair⟩ := pair
  refine ⟨pad.legal,cert,pair.strip.gp,pair.strip.dis,hist,?_,?_,fun c mc l r br =>
    run c mc l br.left r br.right br⟩
  · exact fun c mc v mv => clear c mc v mv ((cert.directions d).valid _ mc)
  intro c mc l ml r mr p mp q mq lt
  rw [←(cert.directions (!d)).source] at mp mq
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mp
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mq
  exact sep _ mc _ ml _ mr _ mu _ mv lt ((cert.directions d).valid _ mc)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
