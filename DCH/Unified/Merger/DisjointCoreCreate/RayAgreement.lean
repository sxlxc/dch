module
public import DCH.Unified.Merger.DisjointCoreCreate.ExitMatch
public import DCH.Merger.PhaseShoot
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open MergerInit SymbolicCreate Archive Bridge Overlay Filter
namespace Anchors
variable {I : Inputs} {b : Bool} {t : Params} {S T : Finset Point} {G : Finset Shortcut}

private theorem correspond {ms : List Marker} {cs : List Selected}
    (rows : List.Forall₂ (Agrees I.points t) ms cs) :
    ∀ m ∈ ms, ∃ c ∈ cs, Agrees I.points t m c := by
  induction rows with
  | nil => simp
  | cons a _ ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl|h
    · exact ⟨_,List.mem_cons_self,a⟩
    obtain ⟨c,u,v⟩ := ih m h
    exact ⟨c,.tail _ u,v⟩

theorem faithful {x : Data} (legal : I.Legal) (b : Bool)
    (sym : (x.cuts (!b)).map Cut.symbolic = cutPlan I (!b)) :
    ∀ᶠ p in levels, let J := painted p I ∅
      Faithful I b p (J.side b).toFinset (J.side (!b)).toFinset (x.family p (!b)) := by
  filter_upwards [Ray.stream_correct legal b,accurate I.points,TieBookWrapper.initial I,
    TieBookWrapper.padded legal ∅,plan legal] with p cand cmp eq pad spec
  change painted p I ∅ = evaluated p I at eq
  change TieBookWrapper.Padded I (painted p I ∅) at pad
  rw [eq] at pad spec ⊢
  intro J
  have good : (Inputs.mk (J.side b) (J.side (!b))).Legal := by
    cases b
    · exact pad.legal
    exact ⟨pad.legal.2,pad.legal.1⟩
  obtain ⟨V,init,rows,_⟩ := greedy_initial good cmp cand
  obtain ⟨_,d,run,ok,_,_,family⟩ := spec b
  rw [← sym,List.filterMap_map] at family
  have fam : x.family p (!b) = d.out.cuts.toFinset := family
  have result := run.start
  change (initializeSelected (J.side b) (J.side (!b))).1 = some V at init
  change (initialReal (J.side b) (J.side (!b))).1 = some d.out at result
  simp only [initialReal,init,Option.some.injEq] at result
  have sel : d.out.selections = V := congrArg Batch.selections result.symm
  rw [fam]
  refine ⟨_,ok.maximal,fun m hm => ?_⟩
  obtain ⟨c,k,a⟩ := correspond (I:=I) rows _ hm
  rw [← sel,← run.labels] at k
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp k
  exact ⟨_,List.mem_toFinset.mpr hq,a⟩

theorem same_label (c d : PointCertificate S T G) (e : c.origin = d.origin) :
    Selected.ofCertificate c = Selected.ofCertificate d := by
  have same (dir : Bool) : SiteInput.exitPoint c dir = SiteInput.exitPoint d dir := by
    let v : SiteInput S := ⟨_,d.rays⟩
    obtain ⟨on_,hit,_⟩ := v.probe_exit c e dir
    exact (v.probe_exit d rfl dir).2.2 _ on_ hit
  have l : c.left = d.left := same false
  have r : c.right = d.right := same true
  unfold Selected.ofCertificate;rw [e,l,r]

theorem point_good {p q a : Loc} {y : Option Loc} {m : Marker} (hi : Bool)
    (adj : Adjacent (upperVertices S) (p.eval t) (q.eval t))
    (mem : m ∈ greedy none (Ray.stream I b)) (orig : m.origin = .point (endpoint hi p q).point)
    (col : (if hi then m.left else m.right) = exitColumn p q a y) :
    Good I b t S T ((endpoint hi p q).eval t).1 hi (pointSpec hi p q (some a) y) := by
  have vertex : (endpoint hi p q).eval t ∈ upperVertices S := by
    cases hi
    · exact adj.2.1
    exact adj.1
  rintro G ⟨Q,_,rel⟩ e eq i j
  cases e with
  | equality e => exact (e.no_vertex vertex eq.symm).elim
  | selected d =>
    have same := upperVertex_x_injective vertex d.rays.vertex eq.symm
    obtain ⟨c,_,agree⟩ := rel m mem
    have pos := agree.atOrigin
    rw [orig] at pos
    have label := same_label c d ((upperVertex_x_injective vertex c.rays.vertex pos).symm.trans same)
    rw [label] at agree
    exact point_matches adj same agree col i j

end Anchors

end DCH.Unified.Merger.DisjointCoreCreate
