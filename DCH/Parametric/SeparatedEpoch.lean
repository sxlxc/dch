module

public import DCH.Parametric.LiftReplay
public import DCH.Parametric.SymbolicPrice
public import DCH.Parametric.QueryProjection
public import DCH.Parametric.ReachableSpace
import Mathlib.Tactic

/-! The complete measured symbolic epoch on arbitrary input has genuine
separated comparison executions. The comparison primary receives lifted
points, while the runtime resident heaps receive the original points. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament IntervalTree IntervalTree.Maintenance Lifted Filter
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ→Merger.Inputs→Merger.LocatorTable→Prop}
  {φ : σ→ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {A : Instance H D}
  {V : Type} {E : ℕ→ℕ} {hp : VerticalHeap V E} {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ}

structure Comparison (s : Dynamic hs A hp point tag j) (idx : Sentinels.Symbolic.Mutable V) (ps : List Point)
    (d : ℕ) (sc : List SCall) (η : ℝ) where
  order : Columns.Dictionary.Key ≃o Columns.Dictionary.Key
  specializes : ∀ p∈ps.toFinset,Sentinels.Symbolic.inversePoint order p=Perturb.lift (Perturb.serialError tag) η p
  other : Dynamic hs A (Relabel.both hp order.toOrderEmbedding) (Sentinels.Symbolic.inversePoint order ∘ point)
    (tag ∘ Relabel.point order.toOrderEmbedding) j
  time : ℕ
  primary : ℕ
  frames : Frames (pointEquiv order) s.outer other.outer
  history : Dynamic.CostTrace other (ps.map (pointEquiv order)) d
    (sc.map (Sentinels.Symbolic.Call.real (Perturb.lift (Perturb.serialError tag) η) tag η)) time primary
  separated : PairSeparated (↑(ps.map (pointEquiv order)).toFinset : Set Point)
  project : idx.real tag η=Relabel.mutable order.toOrderEmbedding other.index
  dominates : (ExecSymbolic hp point tag j (Sentinels.Symbolic.empty hp) sc).time≤Sentinels.Symbolic.multiplier*
    (SecondaryCall.run (Relabel.both hp order.toOrderEmbedding) (Sentinels.Symbolic.inversePoint order ∘ point)
      (tag ∘ Relabel.point order.toOrderEmbedding) j (Maintenance.start (Relabel.both hp order.toOrderEmbedding))
      (sc.map (Sentinels.Symbolic.Call.real (Perturb.lift (Perturb.serialError tag) η) tag η))).time

theorem SymbolicTrace.comparison {s : Dynamic hs A hp point tag j} {idx ps d sc cs w elapsed prim}
    (r : SymbolicTrace s idx ps d sc cs w elapsed prim) :
    ∀ᶠ η in Perturb.PositiveLimit, Nonempty (Comparison s idx ps d sc η) := by
  let S := ps.toFinset
  have inj : Set.InjOn tag S := fun p mp q mq eq => (r.decode p (List.mem_toFinset.mp mp)).symm.trans
    ((congrArg point eq).trans (r.decode q (List.mem_toFinset.mp mq)))
  obtain ⟨T,replay⟩ := r.replay (S:=S) Finset.Subset.rfl
  have sim := Sentinels.Symbolic.run_dominated_on hp point tag tag j sc S T inj r.source
  have chains := Perturb.upperChain_lift S (Perturb.serialError tag) (fun p _ => Perturb.serialError_tendsto tag p)
  filter_upwards [sim,chains] with η simη chainsη
  obtain ⟨sep,e,inv,same,price⟩ := simη
  let f := pointEquiv e
  let v := Perturb.lift (Perturb.serialError tag) η
  have on (p) (m:p∈S) : f p=v p := inv _ (Finset.mem_union_left _ m)
  obtain ⟨b,wb,pb,frames,hist⟩ := replay f η (coherent_of S f on chainsη)
    (fun p m => inv _ (Finset.mem_union_right _ m)) (Relabel.both hp e.toOrderEmbedding)
  have mapped : (ps.map f).toFinset=S.image f := by ext p;simp [S]
  have equal : (ps.map f).toFinset=S.image v := mapped.trans (Finset.image_congr on)
  refine ⟨⟨e,on,b,wb,pb,frames,hist,equal ▸ sep,?_,price⟩⟩
  exact (congrArg (fun a : Sentinels.Symbolic.Mutable V => a.real tag η) r.index.symm).trans
    (same.trans (congrArg (Relabel.mutable e.toOrderEmbedding) hist.index))

theorem SymbolicTrace.arbitrary_epoch {s : Dynamic.Local hs hp point tag j} {idx ps d sc cs w elapsed prim}
    (r : SymbolicTrace s idx ps d sc cs w elapsed prim) (big : 256≤j) (mon : Monotone E) :
    w≤symbolicFee hs hp*((ps.length+2^j)*j+d*(E (j^4))^2) := by
  obtain ⟨η,⟨c⟩⟩ := r.comparison.exists
  exact r.shadow_price big mon c.order c.history (List.length_map ..) c.separated c.dominates

theorem SymbolicTrace.queryRep {s : Dynamic hs A hp point tag j} {idx ps d sc cs w elapsed prim}
    (r : SymbolicTrace s idx ps d sc cs w elapsed prim) (big : 256≤j) :
    Sentinels.Symbolic.QueryRep j hp s.outer.epoch.lines tag idx := by
  apply Sentinels.Symbolic.of_shadow big
  filter_upwards [r.comparison] with η ⟨c⟩
  obtain ⟨act,valid⟩ := c.other.represented
  obtain ⟨few,cap⟩ := c.history.volume.1.entries.1.capacity big
  refine ⟨⟨c.order,(fun p m => c.specializes _ (r.plain.live m)),c.other.index,c.project,_,_,act,valid,?_,few,cap⟩⟩
  rw [family_cover,frame_covered,c.frames.lines]
  exact Finset.image_congr (fun p m => c.specializes _ (r.plain.live m))

end DCH.Parametric.Outer.Catalog
