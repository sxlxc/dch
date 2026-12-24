module

public import DCH.Parametric.SeparatedEpoch
public import DCH.Parametric.TraceHandles
import Mathlib.Tactic

/-! Recover the real comparison and endpoint history at the entry of a
single publication. The symbolic prefix may end inside a public update. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament IntervalTree IntervalTree.Maintenance Lifted Filter
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ→Merger.Inputs→Merger.LocatorTable→Prop}
  {φ : σ→ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {A : Instance H D}
  {V : Type} {E : ℕ→ℕ} {hp : VerticalHeap V E} {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ}

open Perturb BTree
variable {s : Dynamic hs A hp point tag j} {idx ps d sc cs w elapsed prim}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

theorem Dynamic.CostTrace.endpoints {s : Dynamic hs A hp point tag j}
    (r : Dynamic.CostTrace s ps d cs elapsed prim) :
    (cs.flatMap SecondaryCall.endpoints).length≤2^(j+6) := by
  rw [SecondaryCall.stream_length]
  let K := (cs.map SecondaryCall.chunks).sum
  have ⟨vol,_⟩ := r.volume
  have reach := vol.entries.1
  have ⟨count,live,_,bank⟩ := reach.counts
  have cap : ps.length≤2^(j+1) := count ▸ s.outer.epoch.capacity
  have hpos : 0<rankBudget j := Nat.add_pos_left (by decide) _
  have pay : K*rankBudget j ≤ (7*(ps.length+d))*rankBudget j := by
    rw [Nat.mul_comm 7 _,Nat.mul_assoc]; exact (Nat.le_add_right ..).trans bank
  have enough := Nat.le_of_mul_le_mul_right pay hpos
  change 2*K≤_
  rw [pow_succ] at cap; rw [pow_add,show (2:ℕ)^6=64 by decide]; omega

structure PublicationEntry (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ)
    (j : ℕ) (idx : Sentinels.Symbolic.Mutable V) (ids : List ℕ)
    (rs : List Sentinels.Symbolic.Report) (η : ℝ) where
  order : Columns.Dictionary.Key ≃o Columns.Dictionary.Key
  shadow : Mutable (V × V)
  project : idx.real tag η=Relabel.mutable order.toOrderEmbedding shadow
  past : List ℝ
  track : shadow.endpoints=(Addressed.run (degree j) past).ret
  room : past.length+(Sentinels.Symbolic.endpoints rs).length≤2^(j+6)
  legal : SecondaryCall.Legal (Relabel.both hp order.toOrderEmbedding)
    (Sentinels.Symbolic.inversePoint order ∘ point) (tag ∘ Relabel.point order.toOrderEmbedding)
    j shadow (.publish ids (rs.map (Sentinels.Symbolic.Report.real (lift (serialError tag) η) tag η)))
  fresh : FreshWrites (tag ∘ Relabel.point order.toOrderEmbedding) shadow
    (.publish ids (rs.map (Sentinels.Symbolic.Report.real (lift (serialError tag) η) tag η)))
  ordered : ∀r∈rs,r.Ordered tag η
  labels : ∀r∈rs,r.Tickets (lift (serialError tag) η) (tag ∘ Relabel.point order.toOrderEmbedding) tag

theorem SymbolicTrace.at_publication {pre tail : List SCall}
    (r : SymbolicTrace s idx ps d sc cs w elapsed prim)
    (cut : sc=pre++(.publish ids rs::tail)) (big : 256≤j) (mon : Monotone E) :
    let before := ExecSymbolic hp point tag j (Sentinels.Symbolic.empty hp) pre
    ∀ᶠ η in PositiveLimit, Nonempty (PublicationEntry hp point tag j before.ret.data ids rs η) := by
  subst sc
  let S := ps.toFinset
  have inj : Set.InjOn tag S := fun p mp q mq eq => (r.decode p (List.mem_toFinset.mp mp)).symm.trans
    ((congrArg point eq).trans (r.decode q (List.mem_toFinset.mp mq)))
  let event := Sentinels.Symbolic.Call.publish ids rs
  have source : ∀c∈pre,c.From S := fun c m => r.source _ (List.mem_append_left _ m)
  have reports : event.From S := r.source _ (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨T,replay⟩ := r.replay (S:=S) Finset.Subset.rfl
  have sim := Sentinels.Symbolic.run_dominated_on hp point tag tag j pre S
    (T ∪ event.points.toFinset) inj source
  have chains := Perturb.upperChain_lift S (Perturb.serialError tag) (fun p _ => Perturb.serialError_tendsto tag p)
  filter_upwards [sim,chains,Sentinels.Symbolic.describe_ordered S tag inj] with η simη chainsη sort_
  obtain ⟨sep,e,inv,same,_⟩ := simη
  let f := pointEquiv e
  let v := lift (serialError tag) η
  let real_ := Sentinels.Symbolic.Call.real v tag η
  let actual := pre.map real_
  let twin := Relabel.both hp e.toOrderEmbedding
  have on (p) (m:p∈S) : f p=v p := inv _ (Finset.mem_union_left _ m)
  obtain ⟨b,wb,pb,_,hist⟩ := replay f η (coherent_of S f on chainsη)
    (fun p m => inv _ (Finset.mem_union_right _ (Finset.mem_union_left _ m))) twin
  have mapped : (ps.map f).toFinset=S.image f := by ext p;simp [S]
  have equal : (ps.map f).toFinset=S.image v := mapped.trans (Finset.image_congr on)
  have separated : PairSeparated (↑(ps.map f).toFinset : Set Point) := by rw [equal];exact sep
  have legal := hist.legal separated
  have clean := hist.fresh
  rw [List.map_append,List.map_cons,fresh_append] at clean
  have bounded := hist.endpoints
  rw [List.map_append,List.map_cons,SecondaryCall.legal_append] at legal
  have ordered (q) (hq : q∈rs) : q.Ordered tag η := by
    obtain ⟨B,sub,pre',post,xs,seq,nz,mem⟩ := reports q hq
    exact sort_.2 B sub pre' post xs seq nz q mem
  have space : (actual.flatMap SecondaryCall.endpoints).length+
      (Sentinels.Symbolic.endpoints rs).length≤2^(j+6) := by
    rw [List.map_append,List.map_cons,List.flatMap_append,List.flatMap_cons,
      List.length_append,List.length_append] at bounded
    have count : (real_ event).endpoints.length=(Sentinels.Symbolic.endpoints rs).length := by
      change (endpointStream (rs.map (Sentinels.Symbolic.Report.real v tag η))).length=_
      rw [Sentinels.Symbolic.endpoints_real _ _ v rs ordered,List.length_map]
    change (actual.flatMap SecondaryCall.endpoints).length+((real_ event).endpoints.length+_)≤_ at bounded
    omega
  have track := (legal.1.history.price big mon [] rfl
    (by simpa only [List.length_nil,Nat.zero_add] using (Nat.le_add_right _ _).trans space)).1
  refine ⟨⟨e,_,same,_,track,?_,legal.2.1,clean.2.1,ordered,?_⟩⟩
  · simpa only [List.append_nil,List.length_reverse] using space
  · intro q hq a ha
    have member : a.point∈event.points.toFinset := List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨q,hq,List.mem_map_of_mem ha⟩)
    have eq := inv _ (Finset.mem_union_right _ (Finset.mem_union_right _ member))
    exact congrArg tag ((congrArg (Relabel.point e.toOrderEmbedding) eq.symm).trans
      (Sentinels.Symbolic.relabel_inverse e a.point))

end DCH.Parametric.Outer.Catalog
