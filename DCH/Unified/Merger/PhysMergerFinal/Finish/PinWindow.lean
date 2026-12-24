module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinStatic
import Mathlib.Tactic

/-! A single clipped window serves all sufficiently small perturbations. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open SpineCore.Init TwoPhaseEngine Overlay Historical PhysMergerStep Set
namespace PinCourse
variable {d : Bool} {z : SiteData} {τ : Params}

variable {x : Data} {w : SpineBack.Window}

def Exact (x : Data) (w : SpineBack.Window) (I : Inputs) (G : Finset Point) : Prop :=
  ∀ᶠ t in levels, ∀ d, ∀ v, v ∈ w.clipped d ↔ v ∈ course x d ∧ ∃ z ∈ w.sites.mid,
    Selective.Located t (Axis.columns t (painted t I G) x) v z

theorem Exact.local (valid : Exact x w I G) : Selective.Local x w I G := by
  filter_upwards [valid] with τ eq d v mv
  exact ((eq d v).mp mv).2

theorem split {vs : List Loc} {L R : ℝ}
    (ord : Selective.Increasing τ vs) :
    ∃ pre stop, vs = pre ++ ((vs.filter fun v =>
      decide ((v.eval τ).1 ∈ Ico L R)) ++ stop) := by
  induction vs with
  | nil => exact ⟨[],[],rfl⟩
  | cons v vs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    by_cases below : (v.eval τ).1 < L
    · have out : (v.eval τ).1 ∉ Ico L R := fun h => below.not_ge h.1
      obtain ⟨pre,stop,eq⟩ := ih tail
      exact ⟨v::pre,stop,by simp only [List.filter_cons,decide_eq_true_eq,ite_eq_right out,
        List.cons_append, List.cons.injEq,true_and]; exact eq⟩
    by_cases above : R ≤ (v.eval τ).1
    · have empty : ∀ w ∈ v::vs, (w.eval τ).1 ∉ Ico L R := by
        intro w mw n
        rcases List.mem_cons.mp mw with rfl|mw
        · exact n.2.not_ge above
        exact n.2.not_ge (above.trans (head w mw).le)
      refine ⟨[],v::vs,?_⟩
      have nil : ((v::vs).filter fun w => decide ((w.eval τ).1 ∈ Ico L R)) = [] :=
          List.filter_eq_nil_iff.mpr (by simpa using empty)
      rw [nil,List.nil_append,List.nil_append]
    have active : (v.eval τ).1 ∈ Ico L R := ⟨not_lt.mp below,not_le.mp above⟩
    have rest : ∃ stop, vs = (vs.filter fun w =>
        decide ((w.eval τ).1 ∈ Ico L R)) ++ stop := by
      clear ih ord
      induction vs with
      | nil => exact ⟨[],rfl⟩
      | cons w ws ih =>
        by_cases mid : (w.eval τ).1 < R
        · have live : (w.eval τ).1 ∈ Ico L R :=
            ⟨active.1.trans (head _ List.mem_cons_self).le,mid⟩
          obtain ⟨stop,eq⟩ := ih (fun u mu => head _ (.tail _ mu))
            (List.pairwise_cons.mp tail).2
          exact ⟨stop,by simp only [List.filter_cons,decide_eq_true_eq,ite_eq_left live,
            List.cons_append,List.cons.injEq,true_and]; exact eq⟩
        have empty : ∀ u ∈ w::ws, (u.eval τ).1 ∉ Ico L R := by
          intro u mu n
          rcases List.mem_cons.mp mu with rfl|mu
          · exact mid n.2
          exact mid (((List.pairwise_cons.mp tail).1 _ mu).trans n.2)
        have nil : ((w::ws).filter fun u => decide ((u.eval τ).1 ∈ Ico L R)) = [] :=
          List.filter_eq_nil_iff.mpr (by simpa using empty)
        exact ⟨w::ws,by rw [nil,List.nil_append]⟩
    obtain ⟨stop,eq⟩ := rest
    exact ⟨[],stop,by simp only [List.filter_cons,decide_eq_true_eq,ite_eq_left active,
      List.nil_append,List.cons_append,List.cons.injEq,true_and];exact eq⟩

theorem choose (graph : Graph x root h) (logic : BareLogical x I G u)
    (sites : Slice SiteData) (cuts : Bool → Slice Loc) (limit : Bool → Word)
    (ord : spine x = sites.full) (lanes : ∀ d, x.lane d = (cuts d).full)
    (tiles : ∀ᶠ t in levels, ∃ L R,
      SpineCore.Interval (Axis.columns t (painted t I G) x) L R sites.mid) :
    ∃ w : SpineBack.Window, w.sites = sites ∧ w.cuts = cuts ∧ w.limit = limit ∧
      Interval x w ∧ Exact x w I G := by
  have sub : sites.mid ⊆ spine x := fun _ m => by simp [ord,Slice.full,m]
  have ac := access graph
  obtain ⟨τ,m,test,L,R,part⟩ := ((models_before logic).and ((Compare.uniform x).and tiles)).exists
  let clip (d : Bool) := (course x d).filter fun v => decide ((v.eval τ).1 ∈ Ico L R)
  have tr (d) : ∃ pre stop, course x d = pre ++ (clip d ++ stop) :=
    split ((Selective.increasing m d).filter _)
  choose pre stop cuts_ using tr
  let w : SpineBack.Window := ⟨sites,cuts,clip,stop,fun _ => [],limit,
    fun _ => List.nodup_nil,fun _ => List.nil_subset _⟩
  refine ⟨w,rfl,rfl,rfl,⟨ord,lanes,fun d => ⟨pre d,cuts_ d⟩,fun _ => rfl⟩,?_⟩
  filter_upwards [models_before logic,Compare.uniform x] with σ now ok d v
  change v ∈ clip d ↔ v ∈ course x d ∧ ∃ z ∈ sites.mid, _
  rw [show v ∈ clip d ↔ _ from List.mem_filter,decide_eq_true_eq]
  apply and_congr_right
  intro mv
  have all := inAll (b:=d) (List.mem_filter.mp mv).1
  rw [← (PinUndo.interval_iff part m.shape.order sub).2]
  exact exists_congr fun z => and_congr_right fun mz =>
    (inside_iff ac m test all (sub mz)).symm.trans (inside_iff ac now ok all (sub mz))

end PinCourse
end DCH.Unified.Merger.PhysMergerFinal.Finish
