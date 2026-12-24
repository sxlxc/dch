module

public import DCH.Parametric.HistoryProjection
public import DCH.Perturb.LexEquivalence
import Mathlib.Tactic

/-! Compare the entire online, unperturbed-payload history to a genuine
separated real execution. No heap query, update, or cost oracle is ever
taken on a symbolic point. The auxiliary decoder is total and recovers
the original ticket coordinates throughout the finite history. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic
open Perturb Parametric Cslib.Algorithms.Lean Filter Maintenance
open scoped Classical

def Call.points (c : Call) := c.reports.flatMap (fun r => r.arcs.map Arc.point)

def inversePoint (e : Columns.Dictionary.Key ≃o Columns.Dictionary.Key) (p : Point) :=
  ofLex (e.symm (toLex p))

@[simp] theorem relabel_inverse (e : Columns.Dictionary.Key ≃o Columns.Dictionary.Key) (p : Point) :
    Relabel.point e.toOrderEmbedding (inversePoint e p)=p := congrArg ofLex (e.apply_symm_apply _)

theorem run_dominated_on {H : Type} {D : ℕ→ℕ} (hp : VerticalHeap H D) (point : ℕ→Point) (tag ticket : Point→ℕ)
    (j : ℕ) (cs : List Call) (S : Finset Point) (extra : Finset Point) (ht : Set.InjOn tag S) (source : ∀ c∈cs, c.From S) :
    let z := run hp point (powers tag) ticket j (empty hp) cs
    ∀ᶠ η in PositiveLimit, let v := lift (serialError tag) η
      PairSeparated (↑(S.image v) : Set Point) ∧ ∃ e : Columns.Dictionary.Key ≃o Columns.Dictionary.Key,
        (∀ p∈S∪extra, inversePoint e p=v p) ∧
        let twin := Relabel.both hp e.toOrderEmbedding
        let shadow := SecondaryCall.run twin (inversePoint e ∘ point) (ticket ∘ Relabel.point e.toOrderEmbedding)
          j (Maintenance.start twin) (cs.map (Call.real v tag η))
        z.ret.data.real tag η=Relabel.mutable e.toOrderEmbedding shadow.ret ∧ z.time≤multiplier*shadow.time := by
  let T := (S ∪ extra) ∪ (cs.flatMap Call.points).toFinset
  let v (η : ℝ) := lift (serialError tag) η
  let E (η : ℝ) := LexTransport.equivalence (v η) T.toList
  let ticket' (η : ℝ) := ticket ∘ Relabel.point (E η).toOrderEmbedding
  have inv : ∀ᶠ η in PositiveLimit, ∀ p∈T, Relabel.point (E η).toOrderEmbedding (v η p)=p :=
    (LexTransport.eventual T tag).mono fun η h p m => congrArg ofLex (h p m)
  have ⟨price,same⟩ := run_real hp point tag ticket v ticket' j (empty hp) cs (by
    intro c hc r hr
    obtain ⟨B,sub,pre,post,xs,seq,nz,mem⟩ := source c hc r hr
    filter_upwards [describe_ordered S tag ht,inv] with η ordered inside
    refine ⟨ordered.2 B sub pre post xs seq nz r mem,?_⟩
    intro a ha
    exact congrArg ticket (inside a.point (Finset.mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨c,hc,List.mem_flatMap.mpr ⟨r,hr,List.mem_map_of_mem ha⟩⟩))))
  )
  filter_upwards [lifted_pair_separation S tag ht,inv,same] with η sep invη equal
  let e := E η
  let d := inversePoint e ∘ point
  have decoder : Relabel.point e.toOrderEmbedding ∘ d=point := funext fun i => relabel_inverse e (point i)
  have h := Relabel.history_projects hp e.toOrderEmbedding d (ticket' η) j (Maintenance.start (Relabel.both hp e.toOrderEmbedding))
    (cs.map (Call.real (v η) tag η))
  rw [decoder,Relabel.empty_projects] at h
  rw [empty_real] at equal
  rw [equal] at h
  refine ⟨sep,e,fun p m => ?_,h.1,price.trans (Nat.mul_le_mul_left _ h.2)⟩
  apply (Relabel.injective e.toOrderEmbedding)
  exact (relabel_inverse e p).trans (invη _ (Finset.mem_union_left _ m)).symm

theorem run_dominated {H : Type} {D : ℕ→ℕ} (hp : VerticalHeap H D) (point : ℕ→Point) (tag ticket : Point→ℕ)
    (j : ℕ) (cs : List Call) (S : Finset Point) (ht : Set.InjOn tag S) (source : ∀ c∈cs, c.From S) :
    let z := run hp point (powers tag) ticket j (empty hp) cs
    ∀ᶠ η in PositiveLimit, let v := lift (serialError tag) η
      PairSeparated (↑(S.image v) : Set Point) ∧ ∃ e : Columns.Dictionary.Key ≃o Columns.Dictionary.Key,
        (∀ p∈S, inversePoint e p=v p) ∧
        let twin := Relabel.both hp e.toOrderEmbedding
        let shadow := SecondaryCall.run twin (inversePoint e ∘ point) (ticket ∘ Relabel.point e.toOrderEmbedding)
          j (Maintenance.start twin) (cs.map (Call.real v tag η))
        z.ret.data.real tag η=Relabel.mutable e.toOrderEmbedding shadow.ret ∧ z.time≤multiplier*shadow.time := by
  simpa only [Finset.union_empty] using run_dominated_on hp point tag ticket j cs S ∅ ht source

end DCH.IntervalTree.Sentinels.Symbolic
