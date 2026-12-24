module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseActions
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseBill
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseExecute
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Density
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


open SpineCore.Init
variable {old src : Data} {P : Data → Heap → Prop}

/-- Retagging preserves the endpoints of each original spine column. -/
theorem Executing.columns {rest : List Job}
    (p : Executing I P old src x h js) (ok : Preserved I root P)
    (q : Executing I P old src dst k rest) (lab : Relabeled x dst) :
    ∀ᶠ τ in levels, SameColumns lab (Axis.columns τ (I τ) x) (Axis.columns τ (I τ) dst) := by
  obtain ⟨_,_,⟨_,_,before⟩,aligned⟩ := ok.facts p.represented
  obtain ⟨_,_,⟨_,_,after⟩,aligned'⟩ := ok.facts q.represented
  filter_upwards [p.paired,q.paired,aligned,aligned'] with τ a b c d
  exact lab.columns (τ:=τ) (A:=I τ) ⟨before.nonempty,before.streams,c.1,c.2⟩
    ⟨after.nonempty,after.streams,d.1,d.2⟩ (fun i => (a i).2) (fun i => (b i).2)

/-- An originally ordered sublist visits at most one column per locator.
The cost of visiting enabled locators removed by a job is thus charged once. -/
theorem Executing.tally (p : Executing I P old src x h js) (ok : Preserved I root P)
    (acts : Actions I root js x h dst k ticks) (sub : ss.Sublist (spine x)) :
    ∃ ts, ts.Sublist (spine dst) ∧ ts.length = ss.length ∧
      ∀ᶠ τ in levels, ∀ d, Selective.bill x τ (Axis.columns τ (I τ) x) d ss ≤
        Selective.bill dst τ (Axis.columns τ (I τ) dst) d ts + ticks := by
  induction acts generalizing ss with
  | nil => exact ⟨ss,sub,rfl,Filter.Eventually.of_forall fun _ _ => by simp⟩
  | @cons x h y g dst k j js l r one _ ih =>
    have next := p.tick ok one
    obtain ⟨pre,vs,tail,_,_,gone,lane,_,processed,_,rfl⟩ := one
    obtain ⟨lab,price⟩ := processed.price lane
    have part : (ss.map (Incident.site lab.tags)).Sublist (spine y) := by
      rw [lab.spine]
      exact sub.map _
    obtain ⟨ts,mts,len,rest⟩ := ih next part
    refine ⟨ts,mts,len.trans (List.length_map ..),?_⟩
    filter_upwards [p.columns ok next lab,(ok.facts p.represented).2.2.2,rest] with τ same a bill d
    have early := price (τ:=τ) same a.1 sub d
    have late := bill d
    omega

open SpineBack

/-- The final spaced certificate pays for all visits except those already
charged to the shortcut sweep. No initial spacing hypothesis is used. -/
theorem Executing.charged {J : Inputs} {G : Finset Point} {u : TieBookWrapper.Name}
    {base : Heap}
    (p : Executing (fun τ => painted τ J G) P old src x h js)
    (ok : Preserved (fun τ => painted τ J G) root P)
    (acts : Actions (fun τ => painted τ J G) root js x h dst k ticks)
    (sub : ss.Sublist (spine x)) (graph : Graph dst root base)
    (logic : Logical dst J G u) :
    ∀ᶠ τ in levels, ∀ d, Selective.bill x τ (Axis.columns τ (painted τ J G) x) d ss ≤
      1035 * ss.length + ticks := by
  obtain ⟨ts,mem,len,bill⟩ := p.tally ok acts sub
  filter_upwards [logic.cert,models logic,History.from_logical logic false,
    History.from_logical logic true,bill] with τ cert m a b amount d
  have pair : History.Paired τ (painted τ J G) dst d := by cases d <;> assumption
  have final := Selective.small_bill cert graph m pair mem.subset
  rw [len] at final
  exact (amount d).trans (Nat.add_le_add_right final _)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
