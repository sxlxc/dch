module

public import DCH.Hull.ChartEpochTicketTransfers
import Mathlib.Tactic

/-! Replay a full charged epoch in a single lifted comparison execution, with the very same number of forced moves. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Buckets (Config)
open Buckets.Stream (inserted schedule removed)
open Maintenance Perturb Filter
open Sentinels.Symbolic (Report editReal retired powers)
namespace Terminal

variable {c : Config} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}
  {v : ℝ → Point → Point} {getId : ℝ → Point → ℕ}

local notation "base" => baseHeap.toVerticalHeap

open Lifted
variable {U : Type} {F : ℕ→ℕ} {I : Instance U F}
  {s₀ : Dynamic hs I base c.point c.tag c.exponent}
  {ps : List Point} {del w elapsed prim : ℕ} {events : List SecondaryCall}


set_option maxRecDepth 4096 in
theorem comparison_count
    (history : SymbolicTrace s₀ idx ps del cs events w elapsed prim) :
    ∃ (η : ℝ) (order : Columns.Dictionary.Key ≃o Columns.Dictionary.Key),
      let v := lift (serialError c.tag) η
      let f := pointEquiv order
      let realCalls := cs.map (Sentinels.Symbolic.Call.real v c.tag η)
      let twin := Relabel.both base order.toOrderEmbedding
      let decoder := f ∘ c.point
      let labels := c.tag ∘ f.symm
      ∃ b : Dynamic hs I twin decoder labels c.exponent, ∃ cost paid,
        Dynamic.CostTrace b (ps.map f) del realCalls cost paid ∧
        transfers c (Sentinels.Symbolic.empty base) cs=
          SecondaryCall.sumFails twin decoder labels c.exponent (Maintenance.start twin) realCalls := by
  let S := ps.toFinset
  have inj : Set.InjOn c.tag S := fun p mp q mq eq =>
    (history.decode p (List.mem_toFinset.mp mp)).symm.trans
      ((congrArg c.point eq).trans (history.decode q (List.mem_toFinset.mp mq)))
  obtain ⟨T,replay⟩ := history.replay (S:=S) Finset.Subset.rfl
  let pool := (S ∪ T) ∪ (cs.flatMap Sentinels.Symbolic.Call.points).toFinset
  let v (η : ℝ) := lift (serialError c.tag) η
  let E (η : ℝ) := LexTransport.equivalence (v η) pool.toList
  let names (η : ℝ) := c.tag ∘ Relabel.point (E η).toOrderEmbedding
  have inv : ∀ᶠ η in PositiveLimit,∀ p∈pool,Relabel.point (E η).toOrderEmbedding (v η p)=p :=
    (LexTransport.eventual pool c.tag).mono fun η h p m => congrArg ofLex (h p m)
  have agree : ∀cmd∈cs, Agrees c.tag v names cmd.reports := by
    intro cmd hc r hr
    obtain ⟨B,sub,pre,post,xs,seq,nz,mem⟩ := history.source cmd hc r hr
    filter_upwards [Sentinels.Symbolic.describe_ordered S c.tag inj,inv] with η ord rev
    refine ⟨ord.2 B sub pre post xs seq nz r mem,?_⟩
    intro a ha
    exact congrArg c.tag (rev a.point (Finset.mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨cmd,hc,List.mem_flatMap.mpr ⟨r,hr,List.mem_map_of_mem ha⟩⟩))))
  have chains := Perturb.upperChain_lift S (serialError c.tag) (fun p _ => serialError_tendsto c.tag p)
  obtain ⟨η,price,rev,ok⟩ :=
    ((transfers_real c (Sentinels.Symbolic.empty base) agree).and (inv.and chains)).exists
  let e := E η
  let f := pointEquiv e
  have on_ (p) (mp : p∈S ∪ T) : f p=v η p :=
    f.symm.injective ((f.symm_apply_apply p).trans (rev _ (Finset.mem_union_left _ mp)).symm)
  let twin := Relabel.both base e.toOrderEmbedding
  obtain ⟨b,cost,paid,_,real⟩ := replay f η
    (coherent_of S f (fun p m => on_ p (Finset.mem_union_left _ m)) ok)
    (fun p m => on_ p (Finset.mem_union_right _ m)) twin
  refine ⟨η,e,b,cost,paid,real,?_⟩
  let d := f ∘ c.point
  have same : Relabel.point e.toOrderEmbedding ∘ d=c.point :=
    funext fun i => Sentinels.Symbolic.relabel_inverse e (c.point i)
  have projected := transfers_project base e.toOrderEmbedding d (names η) c.exponent
    (Maintenance.start twin) (cs.map (Sentinels.Symbolic.Call.real (v η) c.tag η))
  rw [same,Relabel.empty_projects] at projected
  rw [Sentinels.Symbolic.empty_real] at price
  exact price.trans projected

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
