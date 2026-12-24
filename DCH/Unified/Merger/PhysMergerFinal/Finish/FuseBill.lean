module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseActions
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseAwake
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseResetColumns
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical

open Historical DisjointCoreWindow
set_option maxHeartbeats 600000

open Chord AdjacentRun
variable {I : Params → Inputs} {root ticks : ℕ} {h g k : Heap} {x dst : Data}
  {d : Bool} {c : Cut} {t : Mem} {cs gone : List Cut} {vs pre tail us : List Loc}
  {js : List Job} {j : Job}


open SpineCore Selective
variable {τ : Params} {L R : Loc} {v u : Loc} {a b : Columns}
  {z : SiteData} {ss : List SiteData}


private def demand (x : Data) (τ : Params) (a : Columns) (ss : List SiteData) (vs : List Loc) :=
  (ss.map fun z => Selective.inside x τ a z vs).sum

private theorem demand_cons (x : Data) (τ : Params) (a : Columns)
    (ss : List SiteData) (v : Loc) (vs : List Loc) :
    demand x τ a ss (v :: vs) = demand x τ a ss [v] + demand x τ a ss vs := by
  induction ss with
  | nil => rfl
  | cons z ss ih =>
    simp only [demand,List.map_cons,List.sum_cons] at ih ⊢
    have h : Selective.inside x τ a z (v::vs) = Selective.inside x τ a z [v] + Selective.inside x τ a z vs := by
      change Selective.inside x τ a z ([v] ++ vs) = _
      rw [Selective.inside,Selective.inside,Selective.inside,List.filter_append,List.length_append]
    omega

private theorem unique_demand (ord : ss.Pairwise (fun z y => a.hi z ≤ a.lo y)) :
    demand x τ a ss [v] ≤ awake x [v] := by
  induction ss with
  | nil => simp [demand]
  | cons z ss ih =>
    obtain ⟨left,rest⟩ := List.pairwise_cons.mp ord
    have h := ih rest
    rw [demand,List.map_cons,List.sum_cons]
    change Selective.inside x τ a z [v] + demand x τ a ss [v] ≤ _
    by_cases hit : Enabled x v ∧ (v.eval τ).1 ∈ Set.Ico (a.lo z) (a.hi z)
    · have zero : demand x τ a ss [v] = 0 := by
        apply List.sum_eq_zero
        intro i mi
        obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mi
        have miss := (hit.2.2.trans_le (left w mw)).not_ge
        simp [Selective.inside,Set.mem_Ico,miss]
      rw [zero]
      simp only [Selective.inside,awake,List.filter_cons,hit,decide_true,ite_true]
      simp
    simpa only [Selective.inside,List.filter_cons,hit,decide_false,Bool.false_eq_true,ite_false,
      List.filter_nil,List.length_nil,zero_add] using h

private theorem total_demand (ord : ss.Pairwise (fun z y => a.hi z ≤ a.lo y)) :
    demand x τ a ss vs ≤ awake x vs := by
  induction vs with
  | nil => simp [demand,Selective.inside,awake]
  | cons v vs ih =>
    have h : awake x (v::vs) = awake x [v] + awake x vs := by
      change awake x ([v] ++ vs) = _
      rw [awake,awake,awake,List.filter_append,List.length_append]
    rw [demand_cons,h]
    exact Nat.add_le_add (unique_demand ord) ih

variable {lab : Relabeled x dst} {f : Bool}

private theorem extra_visits (same : SameColumns lab a b) (mz : z ∈ spine x)
    (fixed : ∀ v ∈ us, v ∉ vs → Enabled x v → Enabled dst (Relabel.loc lab.tags v))
    (nd : us.Nodup) :
    Selective.inside x τ a z us ≤ Selective.inside dst τ b (Incident.site lab.tags z) (us.map (Relabel.loc lab.tags)) +
      Selective.inside x τ a z vs := by
  let j := fun v => decide (Enabled x v ∧ (v.eval τ).1 ∈ Set.Ico (a.lo z) (a.hi z))
  let k := fun v => decide (Enabled dst (Relabel.loc lab.tags v) ∧
    (v.eval τ).1 ∈ Set.Ico (a.lo z) (a.hi z))
  obtain ⟨lo,hi⟩ := same z mz
  rw [Selective.inside,Selective.inside,lo,hi,List.filter_map,List.length_map]
  change (us.filter j).length ≤ (us.filter k).length + (vs.filter j).length
  rw [←List.length_append]
  apply (nd.sublist List.filter_sublist).length_le_of_subset
  intro v m
  obtain ⟨mv,mj⟩ := List.mem_filter.mp m
  by_cases w : v ∈ vs
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨w,mj⟩)
  obtain ⟨en,r⟩ := of_decide_eq_true mj
  exact List.mem_append_left _ (List.mem_filter.mpr ⟨mv,decide_eq_true ⟨fixed v mv w en,r⟩⟩)

private theorem extra_bill (same : SameColumns lab a b) (lane : x.lane f = pre ++ vs ++ tail)
    (st : Chord.State x root h) (kept : RepairedMarks x dst vs lab)
    (sub : ss ⊆ spine x) :
    Selective.bill x τ a d ss ≤ Selective.bill dst τ b d (ss.map (Incident.site lab.tags)) +
      demand x τ a ss vs := by
  induction ss with
  | nil => simp [Selective.bill]
  | cons z ss ih =>
    have old := ih (fun _ m => sub (.tail _ m))
    have now : Selective.room x τ a d z ≤
        Selective.room dst τ b d (Incident.site lab.tags z) + Selective.inside x τ a z vs := by
      have mz := sub (show z ∈ z::ss from List.mem_cons_self)
      rw [Selective.room,Selective.room,show (Incident.site lab.tags z).polarity = z.polarity from rfl]
      split
      · omega
      have step := extra_visits (τ:=τ) (vs:=vs) (us:=x.lane d) same mz
        (fun _ mv off e => still_enabled st lane kept (mem_all mv) off e)
        (st.lanes d).unique.of_map
      rw [lab.lane]
      omega
    simp only [Selective.bill,demand,List.map_cons,List.sum_cons] at old ⊢
    omega

theorem AdjacentRun.Processed.price (p : Processed x h root f vs dst g t gone)
    (lane : x.lane f = pre ++ vs ++ tail) :
    ∃ lab : Relabeled x dst, ∀ {ss : List SiteData} {τ : Params} {a b : Columns},
      SameColumns lab a b → Ordered x a → ss.Sublist (spine x) → ∀ d,
      Selective.bill x τ a d ss ≤ Selective.bill dst τ b d (ss.map (Incident.site lab.tags)) +
        fee vs gone := by
  have old : (∃ k, Chord.State x root k) ∧ awake x vs ≤ fee vs gone := by
    rcases p.trace with ⟨rfl,_,rfl,_⟩|⟨_,_,_,stripped,_⟩
    · exact ⟨⟨_,p.state⟩,by simp [awake]⟩
    obtain ⟨_,fr,_⟩ := stripped.trace
    refine ⟨⟨_,fr.state⟩,?_⟩
    have bound := fr.awake_bound lane
    unfold fee
    omega
  obtain ⟨⟨_,st⟩,bound⟩ := old
  obtain ⟨lab,kept⟩ := p.marked st lane
  refine ⟨lab,?_⟩
  intro ss τ a b same ord sub d
  apply (extra_bill same lane st kept sub.subset).trans
  exact Nat.add_le_add_left ((total_demand (ord.sorted.sublist sub)).trans bound) _

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
