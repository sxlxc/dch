module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseAfterWipe
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseProcess
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSchedule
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



open AdjacentRun
variable {dst : Data} {us : List Loc}

def Eligible (x : Data) (I : Params → Inputs) (d : Bool) (us : List Loc) :=
  ∀ᶠ τ in levels, ∃ gap : Opening x I d τ, gap.eligible (protectedCuts gap) = us.map (Loc.eval τ)

theorem Eligible.ready (ok : Eligible x I d us) (eq : us = (l::mid) ++ [r]) :
    ReadyRun x I d l r mid := by
  filter_upwards [ok] with τ good
  obtain ⟨m,hit⟩ := good
  exact ⟨m,by rw [matchesRun, hit,eq,List.map_append,List.map_cons,List.map_singleton]⟩

theorem wiped_span (lane : x.lane d = pre ++ us ++ tail)
    (eq : us = (l::mid) ++ [r]) :
    (cleared x d cs us).lane d =
      span (pre.map (wipe us)) (wipe us l) (mid.map (wipe us)) (wipe us r) (tail.map (wipe us)) := by
  change (x.lane d).map (wipe us) = _
  simp only [lane,eq,List.map_append,List.map_cons,span,List.append_assoc,
    List.cons_append,List.nil_append]

theorem AdjacentRun.Processed.origins {J : Inputs} {G : Finset Point}
    (p : Processed x h root d us dst g t gone)
    (lane : x.lane d = pre ++ us ++ tail)
    (tags : TaggedCuts x) (old : ∀ b, SpineFront.HistoricalTips x J G b)
    (src : ∀ b, ∀ z ∈ (x.lane b).map Loc.point, Columns.side z = b) :
    TaggedCuts dst ∧ ∀ b, SpineFront.HistoricalTips dst J G b := by
  rcases p.trace with ⟨_,_,rfl,_⟩|⟨cs,k,m,strip,install⟩
  · exact ⟨tags,old⟩
  obtain ⟨_,fr,_⟩ := strip.trace
  rcases install.born with ⟨_,rfl,_⟩|⟨l,mid,r,c,_,eq,_,model,rfl,_⟩
  · exact ⟨fr.cleared_tagged tags,fr.cleared_tips old⟩
  have seq := wiped_span (cs:=cs) lane eq
  exact ⟨model.tagged seq (fr.cleared_tagged tags) (fun b => by
    change ∀ z ∈ ((x.lane b).map (wipe us)).map Loc.point, Columns.side z = b
    rw [cleared_points];exact src b),
    model.tips seq (fr.cleared_tips old)⟩

theorem small (m : MarkerGap S T H) (few : us.length ≤ 2)
    (hit : m.eligible (protectedCuts m) = us.map (Loc.eval τ)) :
    effect H m = protectedCuts m := by
  have eq : m.guardedCut (protectedCuts m) = none := by
    rw [guardedCut,hit]
    match us with
    | [] | [_] | [_,_] => rfl
    | _::_::_::_ => simp at few
  change protectedCuts m ∪ _ = _
  simp [eq]

theorem AdjacentRun.Processed.geometry (p : Processed x h root d us dst g t gone)
    (geo : ∀ᶠ τ in levels, (I τ).Legal ∧ ∀ b, Tracked x (I τ) τ b)
    (lane : x.lane d = pre ++ us ++ tail) (ready : Eligible x I d us) :
    ∀ᶠ τ in levels, (I τ).Legal ∧ (∀ b, Tracked dst (I τ) τ b) ∧
      (∀ b, d ≠ b → dst.family τ b = x.family τ b) ∧
      ∀ m : Opening x I d τ, m.eligible (protectedCuts m) = us.map (Loc.eval τ) →
        dst.family τ d = effect (x.family τ d) m := by
  have inc : us ⊆ x.lane d := by intro w mw; simp [lane,mw]
  rcases p.trace with ⟨rfl,_,rfl,rfl⟩|⟨cs,k,m,strip,install⟩
  · have fr := Frame.init p.state (p.links d) p.compressed
    filter_upwards [geo] with τ info
    refine ⟨info.1,info.2,fun _ _ => rfl,?_⟩
    intro gap hit
    rw [small _ (by decide) hit,←fr.protected_family info.1 (info.2 d) inc hit,
      Data.family, Data.family,own]
  obtain ⟨_,fr,_⟩ := strip.trace
  have prior := fr.cleared_tracked geo
  have otherLane (τ : Params) (b : Bool) (ne : d ≠ b) :
      (cleared x d cs us).family τ b = x.family τ b := by
    rw [cleared_family,Data.family,other ne];rfl
  rcases install.born with ⟨few,rfl,_⟩|⟨l,mid,r,c,_,eq,nonempty,model,rfl,_⟩
  · filter_upwards [geo,prior] with τ info now
    refine ⟨now.1,now.2,otherLane τ,?_⟩
    intro gap hit
    rw [small _ few hit,cleared_family]
    exact fr.protected_family info.1 (info.2 d) inc hit
  have seq := wiped_span (cs:=cs) lane eq
  have left : (wipe us l).shortcut = none := by simp [wipe,eq]
  have right : (wipe us r).shortcut = none := by simp [wipe,eq]
  have len : mid.map (wipe us) ≠ [] := by simp [nonempty]
  have aim := fr.cleared_ready geo inc eq (ready.ready eq)
  have certified := model.tracked strip.state prior seq left right len aim
  have renewal := model.renew_historical (I:=I) strip.state
    (prior.mono fun _ e => ⟨e.1,e.2 d⟩) seq left right len
  filter_upwards [geo,certified,renewal,aim] with τ info proven renew gap
  obtain ⟨sample,fit⟩ := gap
  obtain ⟨_,witness⟩ := renew sample fit
  refine ⟨proven.1,proven.2,?_,?_⟩
  · intro b ne
    rw [result,Chord.family _ _ _ _ witness.eval,ite_eq_right ne]
    rw [Data.family,other ne]
    exact otherLane τ b ne
  intro gap hit
  have same : (cleared x d cs us).family τ d = protectedCuts gap :=
    (cleared_family d).trans (fr.protected_family info.1 (info.2 d) inc hit)
  obtain ⟨new_,_,_,kept,size⟩ := shrink_gap gap (fun u mu => ((info.2 d).active u mu).2) same
  have run : matchesRun new_ τ (wipe us l) (wipe us r) (mid.map (wipe us)) := by
    rw [matchesRun,size,hit,List.map_map]
    rw [eq,List.map_append,List.map_cons,List.map_singleton]
    rfl
  obtain ⟨w,fresh⟩ := renew new_ run
  have guard : gap.guardedCut (protectedCuts gap) = some w := by
    rw [guardedCut,←size]
    exact fresh.guard
  rw [fresh.current,kept,same]
  change _ = protectedCuts gap ∪ (gap.guardedCut (protectedCuts gap)).toFinset
  simp [guard]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
