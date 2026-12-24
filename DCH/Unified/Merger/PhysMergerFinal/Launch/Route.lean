module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Inner
import Mathlib.Tactic

/-! Both active edges are computed from the original query and the splice locators. An inversion is necessarily strictly inside the splice. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Launch
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}


abbrev End (w : Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  SiteEnd (oldInner w τ) (oldOuter w τ) (family w τ)

structure Route (w : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (inside outside : Point → Loc) : Prop where
  inner : ∀ e, Road true w.ext e τ (w.data.lane (!b)) (oldInner w τ) inside
  outer : ∀ e, Road false w.ext e τ (w.data.lane b) (edited w τ) outside
  stationary : ∀ j ∈ w.data.lane (!b), inside (j.eval τ) = j
  live : ∀ j ∈ w.data.lane b, outside (j.eval τ) = j

theorem routes (w : Work root I J K G u b flip p xs h f src out) :
    ∀ᶠ τ in levels, ∃ inside outside, Route w τ inside outside := by
  filter_upwards [w.ordered, eventually_all.mpr (fun d => Access.simultaneous w.ext (w.data.lane d))]
    with τ ready accurate
  obtain ⟨e,_⟩ := ready
  have sub : Contains w.ext w.ext := fun _ _ lk => lk
  have lane (d : Bool) : Refine.LaneAccess w.data d w.ext τ ((painted τ J G).side d).toFinset :=
    ⟨e.chains d,front_pinned w.post sub d,front_cache w.post sub d,accurate d⟩
  obtain ⟨i,inv,one⟩ := direct_road (lane (!b)) w.lo
  obtain ⟨o,inv',two⟩ := direct_road (lane b) w.hi
  exact ⟨i,o,one,fun d => ⟨(two d).eval,(two d).mem,(two d).step⟩,inv,inv'⟩

theorem height (e : End w τ) : e.point.2 = roof (UpperChain (oldInner w τ)) e.point.1 := by
  cases e with
  | equality g => exact g.height
  | selected c => exact RoofSite.vertex_height c.rays.vertex

def AtStart (w : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (back : Bool) (x : ℝ) (inside outside : Point → Loc) (s : State) : Prop :=
  ∃ i j c d, Starts (!back) (oldInner w τ) x i j ∧ Starts (!back) (edited w τ) x c d ∧
    At s ⟨inside i,inside j,outside c,outside d⟩

def enter (back wall : Bool) : Machine :=
  .seq (port 27) (locate back wall) (mount back wall)

def time (wall : Bool) (n : ℕ) := cost wall n + 1 + 9

theorem enter_runs {frame : Heap}
    (a : Slab τ (frontSource w.post)) {inside outside} (path : Route w τ inside outside)
    (e : End w τ) (inverted : roof (UpperChain (edited w τ)) e.point.1 < e.point.2)
    (st : Station (w.data.lane (!b)) τ wall q e)
    (load : Zone.Loaded s frame q w.lo w.hi) (sub : Contains frame s.heap)
    (inc : Contains w.ext frame) (geo : if wall then q.c.eval τ = e.point else Exact.Intersection q τ e.point)
    (signs : ∀ u ∈ w.lo :: (w.vs ++ [w.hi]), Exact.XSign wall q τ u)
    {y : ℝ} (span : InnerSpan (UpperChain (oldInner w τ)) y ∧ InnerSpan (UpperChain (edited w τ)) y)
    (width : axis (!back) e.point.1 < axis (!back) y) :
    ∃ v, (enter back wall).Runs s v (time wall xs.length) s.size ∧
      v.heap = s.heap ∧ AtStart w τ back e.point.1 inside outside v := by
  have mid : ¬ Zone.Outside w.lo w.hi τ e.point := by
    intro off
    have m := (wing_zero a.fr.edit a.fr.left a.fr.right e off).1
    rw [discretize_exact] at m
    exact inverted.not_ge (closure_iff_roof.mp (mem_clippedRegion.mp m).1).2
  have step := path.outer (!back)
  have outer : Road false frame (!back) τ (w.data.lane b) (edited w τ) outside := by
    refine ⟨step.eval,step.mem,?_⟩
    intro i j arc
    obtain ⟨_,_,_,lk,u,rd,n,rd',p⟩ := step.step _ _ arc
    exact ⟨_,_,_,inc _ _ lk,u,inc _ _ rd,n,inc _ _ rd',p⟩
  obtain ⟨m,c,d,run,hp,cd,pair⟩ := locate_runs load sub inc geo mid signs (a.chains b)
    outer path.live span.2 width
  obtain ⟨i,j,ij,face⟩ := st.start path.stationary span.1 width
  obtain ⟨v,go,hv,at_⟩ := mount_runs pair face ((path.inner _).step _ _ ij.1)
    (by rw [hp];exact fun k row read => sub _ _ (inc k row read))
  exact ⟨v,(Routine.seq_runs (port 27) run go).mono le_rfl (max_le le_rfl run.output_size),
    hv.trans hp,i,j,c,d,ij,cd,at_⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
